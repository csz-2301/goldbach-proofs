"""Build a read-only Leck import snapshot for the admitted public Main library."""

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

from leck_authority import HEX, LIB, load_authority
from leck_source import JUDGE_UID, binding
from verdict_manifest import GRH_MODULE


def public_manifest(project, authority):
    lib = project / LIB
    paths = [lib / "Main.olean", lib / "Statements.olean"]
    for name in ("Lib", "New"):
        paths.extend(sorted((lib / name).rglob("*.olean")))
    modules = []
    for path in paths:
        relative = path.relative_to(lib)
        name = ".".join(relative.with_suffix("").parts)
        if GRH_MODULE.fullmatch(name):
            modules.append(binding(name, path, Path("/project") / LIB / relative))
    return {"targets": ["Main"], "modules": modules, "baseline": {
        "identity": authority["foundation"], "modules": ["Mathlib", "ResearchSupport.Defs"],
        "search_path": ["/project/" + root for root in authority["roots"]]}}


def publish(args):
    project = args.snapshot.resolve(strict=True) / "lean"
    bundle, store = args.bundle.resolve(strict=True), args.store.resolve(strict=True)
    archive = args.output.resolve()
    if archive == store or archive in store.parents or store in archive.parents:
        raise ValueError("Keep the immutable publication separate from the writable kernel store")
    archive.mkdir(mode=0o755, parents=True, exist_ok=True)
    info = archive.stat()
    if info.st_uid != os.geteuid() or info.st_mode & 0o022:
        raise ValueError("Expected a controller-owned publication directory")
    authority, release = load_authority(project, bundle, args.admission)
    with tempfile.TemporaryDirectory(dir=archive) as local:
        work = Path(local)
        source, output, scratch = work / "input", work / "output", work / "tmp"
        source.mkdir()
        for d in (output, scratch):
            d.mkdir()
            os.chown(d, JUDGE_UID, JUDGE_UID)
        (source / "library.json").write_text(json.dumps(public_manifest(project, authority)))
        cmd = ["docker", "run", "--rm", "--pull", "never", "--runtime", "runc", "--network", "none",
               "--read-only", "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "--pids-limit", "128",
               "--user", f"{JUDGE_UID}:{JUDGE_UID}", "--cpus", str(args.jobs), "--memory", "24g", "--memory-swap", "24g",
               "--env", "PATH=/toolchain/bin:/usr/bin:/bin", "--env", "LEAN_SYSROOT=/toolchain",
               "--env", "LEAN_NUM_THREADS=1", "--env", "LECK_WORKER=/judge/worker", "--env", "HOME=/tmp",
               "--env", "GOLDBACH_JUDGE_PATH=" + ":".join("/project/" + p for p in authority["roots"])]
        for host, target, flags in ((project, "/project", ",readonly"), (bundle, "/judge", ",readonly"),
                                    (args.toolchain.resolve(strict=True), "/toolchain", ",readonly"),
                                    (source, "/input", ",readonly"), (store, "/store", ""), (output, "/output", ""),
                                    (scratch, "/tmp", "")):
            cmd.extend(["--mount", f"type=bind,source={host},target={target}{flags}"])
        cmd += ["--workdir", "/project", "--entrypoint", "/judge/leck", release["engine"]["image"], "imports", "publish",
                "--prepared", "/input/library.json", "--artifact-dir", "/store", "--output", "/output",
                "--toolchain-dir", "/project", "--worker", "/judge/worker",
                "--jobs", str(args.jobs), "--threads-per-module", "1"]
        key = subprocess.check_output(cmd, text=True, timeout=7200).strip()
        if not HEX.fullmatch(key):
            raise ValueError("Native publisher did not return a snapshot identity")
        source = output / key
        for f in (source, *source.rglob("*")):
            os.chown(f, os.geteuid(), os.getegid())
            f.chmod(0o555 if f.is_dir() else 0o444)
        dest = archive / key
        try:
            source.rename(dest)
        except OSError:
            if not dest.is_dir():
                raise
            subprocess.run([bundle / "leck", "imports", "validate", dest, "--expected", key], check=True)
        print(dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("snapshot", "toolchain", "bundle", "store", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--admission", type=Path)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    publish(parser.parse_args())
