"""Warm the active Leck kernel store. Run a full sweep or select registered community and GRH modules."""

import argparse
import errno
import hashlib
import json
import logging
import os
import subprocess
import sys
import time
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

from kernel_replay_cache import snapshot_generation
from prepare_proof import guard
from verdict_manifest import GRH_MODULE, GRH_SRC, MODULE, PROOF_MODULE, module_path
from verify_proof import KProofWorker, check_cache


def targets(base, verified):
    """Start with the common GRH root, then community modules, known groups and other GRH roots."""
    grh = base / "lean" / GRH_SRC
    if (grh / "Main.lean").is_file():
        yield ("Main",)
    yield from ((name,) for name in sorted(verified))
    for gap in json.loads((base / "research/gaps.json").read_bytes())["gaps"]:
        names = tuple(gap.get("imports", []))
        if any(PROOF_MODULE.fullmatch(n) or GRH_MODULE.fullmatch(n) for n in names):
            yield names
    for path in sorted(grh.rglob("*.lean")):
        name = ".".join(path.relative_to(grh).with_suffix("").parts)
        if GRH_MODULE.fullmatch(name):
            yield (name,)


def guarded_inputs(base, verified, names, work, *, registered=False):
    for name in names:
        if not MODULE.fullmatch(name) or (PROOF_MODULE.fullmatch(name) and name not in verified):
            raise ValueError(f"unregistered cache target: {name}")
    # Use the production guard to obtain the exact build order. The synthetic module
    # is only a name for the guard's self-import check; no leaf is compiled or judged.
    guard_dir = work / "guard"
    guard_dir.mkdir()
    os.chown(guard_dir, 1000, 1000)
    (guard_dir / "imports.json").write_text(json.dumps(names))
    probe = "Conjectures.Warmup.CacheProbe"
    while (base / "lean" / module_path(probe)).exists():
        probe += "X"
    guard(base, guard_dir, "assembly-closure" if registered else "closure", "/base", "/input/imports.json",
          "lean/" + module_path(probe), "/input", quiet=True)
    project = base / "lean"
    dependencies = (guard_dir / "outside-build-order.txt").read_text().splitlines()
    for name in dependencies:
        if not PROOF_MODULE.fullmatch(name):
            raise ValueError(f"invalid community dependency: {name}")
        source = project / module_path(name)
        if registered and name not in verified:
            raise ValueError(f"Unregistered community dependency: {name}")
        if name in verified:
            if source.is_symlink() or hashlib.sha256(source.read_bytes()).hexdigest() != verified[name]:
                raise ValueError(f"verified source changed: {name}")
    return guard_dir, dependencies


def warm(base, verified, names, work, toolchain, ownership):
    """Explicit legacy KProof cache preparation for callers running that verifier."""
    guard_dir, dependencies = guarded_inputs(base, verified, names, work)
    project = base / "lean"
    check_cache(project, guard_dir)
    exports = work / "exports"
    exports.mkdir()
    KProofWorker.prepare_dependencies(dependencies, guard_dir, project, toolchain, ownership, exports, warm=True)


def warm_group(base, verified, names, cache, root, runtime):
    with tempfile.TemporaryDirectory(dir=cache) as temp:
        work = Path(temp)
        toolchain = root / "toolchains/lean-4.36.0"
        ownership = root / "controller/build-ownership.sh"
        if runtime is None:
            return warm(base, verified, names, work, toolchain, ownership)
        from warm_leck_cache import warm as warm_leck
        guarded, deps = guarded_inputs(base, verified, names, work, registered=True)
        return warm_leck(runtime, base, names, guarded, deps, work, toolchain, ownership)


def sweep(current, cache, root, modules, jobs=1, *, runtime=None, still_current=lambda: True):
    base = current.resolve(strict=True)
    generation = snapshot_generation(base)
    verified = json.loads((base / "verified-imports.json").read_bytes())
    candidates = ((n,) for n in modules) if modules else targets(base, verified)
    # Leck records individual modules, so warming combinations creates no additional cache keys.
    groups = list(dict.fromkeys(g for g in candidates if runtime is None or len(g) == 1))
    started = finished = failed = 0
    pending = {}
    covered = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while finished < len(groups):
            if not still_current():
                logging.info("Active Leck release changed; draining active groups before reloading")
                return None
            active = current.resolve(strict=True)
            if active != base:
                if snapshot_generation(active) != generation:
                    logging.info("Verifier baseline changed; finishing active groups before restarting")
                    return None
                updated = json.loads((active / "verified-imports.json").read_bytes())
                if runtime is not None:
                    # If an existing proof changed, its transitive users may have new keys too.
                    # Start a fresh pass; Leck reuses unrelated artifacts without replay.
                    if any(updated.get(n) != sha for n, sha in verified.items()):
                        return None
                    if not modules:
                        groups.extend((n,) for n in sorted(updated.keys() - verified.keys()))
                verified, base = updated, active
            while started < len(groups) and len(pending) < jobs:
                names = groups[started]
                started += 1
                if runtime is not None and covered.issuperset(names):
                    finished += 1
                    continue
                logging.info("[%d/%d] %s", started, len(groups), ", ".join(names))
                future = pool.submit(warm_group, base, verified, names, cache, root, runtime)
                pending[future] = (names, base)
            if not pending:
                continue
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                names, source_base = pending.pop(future)
                try:
                    result = future.result()
                    if runtime is not None and source_base == base:
                        covered.update(result)
                except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
                    failed += 1
                    logging.warning("Could not warm %s: %s", ", ".join(names), exc)
                    if isinstance(exc, OSError) and exc.errno == errno.ENOSPC:
                        return 1
                finished += 1
                logging.info("Finished %d/%d groups (%d incomplete): %s", finished, len(groups), failed,
                             ", ".join(names))
    if not still_current() or snapshot_generation(current.resolve(strict=True)) != generation:
        return None
    logging.info("Warmed %d/%d groups; %d incomplete", len(groups) - failed, len(groups), failed)
    return int(failed != 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="number of concurrent groups (default: 1)")
    parser.add_argument("modules", nargs="*", help="optional individual modules to warm")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    if any(not (GRH_MODULE.fullmatch(n) or PROOF_MODULE.fullmatch(n)) for n in args.modules):
        parser.error("expected a GRH or registered community module")
    os.umask(0o022)  # Match the runner: read-only inputs must be readable by its sandbox user.
    root = Path("/opt/goldbach-ci")
    from warm_leck_cache import running_config
    from leck_authority import load_authority
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    # The snapshot, controller and running PID are switched in separate operations.
    for _ in range(30):
        runtime = running_config()
        if runtime is not None:
            try:
                _, release = load_authority(runtime.current.resolve(strict=True) / "lean", runtime.bundle)
            except (FileNotFoundError, ValueError) as exc:
                logging.warning("Waiting for the active Leck bundle and its admitted snapshot: %s", exc)
            else:
                break
        time.sleep(2)
    else:
        raise RuntimeError("Primary runner did not become ready")
    version = release["engine"]["version"]
    logging.info("Warming Leck %s in %s (%d group workers)", version, runtime.store, args.jobs)
    status = sweep(runtime.current, runtime.compile_cache, root, args.modules, args.jobs,
                   runtime=runtime, still_current=lambda: running_config() == runtime)
    if status is None:
        # A deployed driver or Python adapter can change as well as the binary. Start with fresh imports.
        os.execv(sys.executable, [sys.executable, "-B", "-u", *sys.argv])
    return status


if __name__ == "__main__":
    raise SystemExit(main())
