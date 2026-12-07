"""Warm kernel records in the currently admitted Leck store, without judging a submission."""
import json
import logging
import os
import subprocess
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from lean_dep_cache import PinnedInputs, pinned_scopes
from leck_authority import LIB, load_authority
from leck_source import JUDGE_UID, binding
from verify_proof import _compile_lean, compile_dependencies, compiler_flags, limits
from verdict_manifest import GRH_MODULE, module_path


@dataclass(frozen=True)
class Runtime:
    current: Path
    bundle: Path
    store: Path
    compile_cache: Path


def running_config():
    """Read only the settings belonging to the active primary, including its release-specific bundle."""
    pid = subprocess.check_output(
        ["systemctl", "show", "goldbach-ci-site-runner.service", "-p", "MainPID", "--value"],
        text=True, timeout=8,
    ).strip()
    if not pid.isdecimal() or pid == "0":
        return None
    names = {"GOLDBACH_SOURCE_JUDGE", "GOLDBACH_TRUSTED_BASE", "GOLDBACH_LECK_BUNDLE",
             "GOLDBACH_LECK_STORE", "GOLDBACH_LEAN_DEP_CACHE"}
    try:
        fields = (Path("/proc") / pid / "environ").read_bytes().split(b"\0")
    except (FileNotFoundError, ProcessLookupError):
        return None
    env = {}
    for field in fields:
        key, _, value = field.partition(b"=")
        if os.fsdecode(key) in names:
            env[os.fsdecode(key)] = os.fsdecode(value)
    if env.get("GOLDBACH_SOURCE_JUDGE") != "leck":
        raise ValueError("Primary runner is not configured to use Leck")
    if not all(env.get(k) for k in ("GOLDBACH_LECK_BUNDLE", "GOLDBACH_LECK_STORE", "GOLDBACH_LEAN_DEP_CACHE")):
        raise ValueError("Primary runner has no admitted bundle, kernel store or compilation cache")
    bundle, store, build_cache = (Path(env[k]).resolve(strict=True) for k in
                                  ("GOLDBACH_LECK_BUNDLE", "GOLDBACH_LECK_STORE", "GOLDBACH_LEAN_DEP_CACHE"))
    if not all(p.is_dir() for p in (bundle, store, build_cache)) or any(
            store == p or store in p.parents or p in store.parents for p in (bundle, build_cache)):
        raise ValueError("Expected separate bundle, Leck store and compilation cache directories")
    return Runtime(Path(env.get("GOLDBACH_TRUSTED_BASE", "/opt/goldbach-ci/proof-bases/current")),
                   bundle, store, build_cache)


def background_flags():
    flags = ["--cpu-shares", "128"]
    if invocation := os.environ.get("INVOCATION_ID"):
        flags.extend(["--label", f"goldbach.cache-warm={invocation}"])
    return flags


def verify_records(runtime, project, toolchain, compiled, work, authority, release, targets, modules, lim):
    roots = ["/project/" + p for p in authority["roots"]]
    manifest = {"targets": list(targets), "modules": modules, "baseline": {
        "identity": authority["foundation"], "modules": ["Mathlib", "ResearchSupport.Defs"], "search_path": roots}}
    request = work / "modules.json"
    request.write_text(json.dumps(manifest), encoding="utf8")
    request.chmod(0o444)
    scratch = work / "leck-tmp"
    scratch.mkdir()
    os.chown(scratch, JUDGE_UID, JUDGE_UID)
    # Compiled inputs and the admitted worker are read-only. Only this kernel process may write records.
    args = ["docker", "run", "--rm", "--pull", "never", "--runtime", "runc", "--network", "none",
            "--read-only", "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "--pids-limit", "128",
            "--user", f"{JUDGE_UID}:{JUDGE_UID}", "--cpus", "1", "--memory", lim.memory, "--memory-swap", lim.memory,
            "--ulimit", "core=0:0", "--log-driver", "none", "--env", "PATH=/toolchain/bin:/usr/bin:/bin",
            "--env", "HOME=/tmp", "--env", "LEAN_SYSROOT=/toolchain", "--env", "LEAN_NUM_THREADS=1",
            "--env", "LECK_WORKER=/judge/worker", "--env", "GOLDBACH_JUDGE_PATH=" + ":".join(roots)]
    args.extend(background_flags())
    for src, dest, writable in ((project, "/project", False), (toolchain, "/toolchain", False),
                                (compiled / "Conjectures", "/project/" + LIB + "/Conjectures", False),
                                (runtime.bundle, "/judge", False), (request, "/modules.json", False),
                                (runtime.store, "/store", True), (scratch, "/tmp", True)):
        args.extend(["--mount", f"type=bind,source={src},target={dest}" + ("" if writable else ",readonly")])
    args += ["--workdir", "/project", "--entrypoint", "/usr/bin/timeout", release["engine"]["image"],
             "--kill-after=10", str(lim.kernel_seconds), "/judge/leck", "verify", "--prepared", "/modules.json",
             "--artifact-dir", "/store", "--jobs", "1", "--threads-per-module", "1", "--json"]
    proc = subprocess.run(args, capture_output=True, text=True, timeout=lim.kernel_seconds + 60)
    try:
        report = json.loads(proc.stdout)
    except ValueError as exc:
        raise RuntimeError(f"Leck produced no report (exit {proc.returncode}): {proc.stderr[-400:]}") from exc
    rows = report.get("modules", [])
    if (proc.returncode or report.get("outcome") != "verified" or set(report.get("targets", ())) != set(targets)
            or not all(r.get("state") in ("reused", "replayed") for r in rows)
            or not set(targets).issubset({r["name"] for r in rows})):
        raise ValueError(f"Leck did not verify the requested roots: {report.get('reason') or report.get('outcome')}")
    reused = sum(r["state"] == "reused" for r in rows)
    logging.info("Leck %s: %d reused, %d replayed (%s)", release["engine"]["version"],
                 reused, len(rows) - reused, ", ".join(targets))
    return {r["name"] for r in rows}


def warm(runtime, base, names, guard, dependencies, work, toolchain, ownership):
    project = base / "lean"
    authority, release = load_authority(project, runtime.bundle)
    lim = limits(guard)
    lim.cpus = 1
    lim.memory = "24g" if lim.memory == "48g" else "16g"
    compiled, proof, out = work / "compiled", work / "source", work / "build"
    community = compiled / "Conjectures"
    community.mkdir(parents=True)
    proof.mkdir()
    out.mkdir()
    os.chown(out, 1000, 1000)
    marker = work / "marker"
    marker.touch()

    @cache
    def flags():
        return [*compiler_flags(project, toolchain, proof, compiled, lim), *background_flags()]

    def build(source, seconds, threads):
        artifact = Path(source).with_suffix(".olean")
        _compile_lean(flags(), source, out, seconds, threads).check_returncode()
        file = out / artifact.name
        subprocess.run(["bash", str(ownership), str(out), str(marker), str(file), "0", "1000"], check=True, timeout=30)
        file.replace(compiled / artifact)

    pinned = PinnedInputs.read(project, guard, runtime.compile_cache)
    _, built = compile_dependencies(dependencies, project, proof, compiled, pinned, pinned_scopes(guard),
                                    lim, runtime.compile_cache, build)
    hashes = {**built, **{n: h for n, h in pinned.modules.items() if GRH_MODULE.fullmatch(n)}}
    modules = []
    for name, h in hashes.items():
        rel = Path(module_path(name)).with_suffix(".olean")
        host = (compiled if name in built else project / LIB) / rel
        modules.append(binding(name, host, Path("/project") / LIB / rel, h.hex()))
    return verify_records(runtime, project, toolchain, compiled, work, authority, release, names, modules, lim)
