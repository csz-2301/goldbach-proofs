"""Admit an immutable Lean foundation and a reviewed native Goldbach judge."""

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

from artifact_digests import canonical_json, file_digest
from kernel_replay_cache import snapshot_generation
from lean_dep_cache import lock_digests


MARKER = ".leck-authority.json"
LIB = ".lake/build/lib/lean"
PARTS = (".olean", ".olean.server", ".olean.private")
HEX = re.compile(r"[0-9a-f]{64}")
HERE = Path(__file__).resolve().parent
POLICY_FILES = ("leck/engine.json", "leck/Policy.lean", "leck/driver.rs", "leck/worker", "leck/build.sh",
                "leck/test_reduction.py", "leck_source.py", "leck_resident.py", "leck_authority.py", "verdict_manifest.py")
NATIVE = ("driver", "policy", "worker", "leck")


def digest(value):
    return hashlib.sha256(canonical_json(value)).hexdigest()


def authority_id(record):
    # Proof-only snapshots inherit a local chain of custody. It is not a portable cache input.
    return digest({k: v for k, v in record.items() if k != "generation"})


def sources(project, controller=HERE):
    return {"lean/CheckLemma.lean": file_digest(project / "CheckLemma.lean").hex(),
            **{"deploy/jenkins/" + p: file_digest(controller / p).hex() for p in POLICY_FILES}}


def seal(repo, bundle):
    controller = repo / "deploy/jenkins"
    data = {"schema": 1, "engine": json.loads((controller / "leck/engine.json").read_bytes()),
            "sources": sources(repo / "lean", controller),
            "binaries": {n: file_digest(bundle / n).hex() for n in NATIVE}}
    (bundle / "bundle.json").write_bytes(canonical_json(data))


def package_roots(project, toolchain):
    env = dict(os.environ, PATH=str(toolchain / "bin") + os.pathsep + os.environ["PATH"])
    paths = subprocess.check_output([toolchain / "bin/lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=project, env=env, text=True, timeout=60).strip().split(os.pathsep)
    roots = []
    for p in map(Path, paths):
        if p.resolve() == (toolchain / "lib/lean").resolve():
            continue
        rel = p.resolve().relative_to(project.resolve()).as_posix()
        if rel != LIB and not re.fullmatch(r"\.lake/packages/[\w.-]+/\.lake/build/lib/lean", rel):
            raise ValueError("Unexpected package search root")
        roots.append(rel)
    if roots.count(LIB) != 1 or len(set(roots)) != len(roots):
        raise ValueError("Invalid foundation search path")
    return roots


def foundation(project, toolchain, roots):
    # Hash the trusted package and toolchain artifacts once, outside the job.
    # Community and GRH modules are bound individually by each guarded request.
    sha = hashlib.sha256(b"goldbach-leck-foundation-v1\0")
    def add(label, data):
        sha.update(label.encode() + b"\0" + data)
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        add(name, file_digest(project / name))
    for label, root in [(p, project / p) for p in roots] + [("toolchain", toolchain / "lib/lean")]:
        add(label, b"")
        if label == LIB:
            stem = root / "ResearchSupport/Defs"
            files = [*stem.parent.glob("Defs.olean*"), *stem.rglob("*.olean*")]
            if not stem.with_suffix(".olean").is_file():
                raise ValueError("Missing definitions root")
        else:
            files = root.rglob("*.olean*")
        for p in sorted(p for p in files if p.name.endswith(PARTS)):
            add(p.relative_to(root).as_posix(), file_digest(p))
    return sha.hexdigest()


def admit(project, toolchain, bundle, output):
    project, toolchain = project.resolve(strict=True), toolchain.resolve(strict=True)
    release = json.loads((bundle / "bundle.json").read_bytes())
    if (release["schema"] != 1 or release["sources"] != sources(project)
            or release["binaries"] != {n: file_digest(bundle / n).hex() for n in NATIVE}
            or release["engine"] != json.loads((HERE / "leck/engine.json").read_bytes())):
        raise ValueError("Bundle differs from the reviewed source or build")
    if output.resolve() == project / MARKER and sources(project, project.parent / "deploy/jenkins") != release["sources"]:
        raise ValueError("Staged snapshot lacks the policy sources required by the publisher")
    commit = subprocess.check_output([toolchain / "bin/lean", "--githash"], text=True).strip()
    if commit != release["engine"]["lean_commit"]:
        raise ValueError("Wrong Lean toolchain")
    roots = package_roots(project, toolchain)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(project / p) for p in roots),
               LEAN_SYSROOT=str(toolchain), PATH=str(toolchain / "bin") + ":" + os.environ["PATH"])
    subprocess.run([bundle / "policy", "validate-foundation"], cwd=project, env=env, check=True, timeout=300)
    record = {"schema": 1, "bundle": digest(release), "foundation": foundation(project, toolchain, roots),
              "locks": [v.hex() for v in lock_digests(project)], "generation": snapshot_generation(project.parent),
              "roots": roots}
    # The install step targets a new staging snapshot. Never overwrite an inherited hard link.
    with output.open("xb") as stream:
        stream.write(canonical_json(record))
    return authority_id(record)


def load_authority(project, bundle, marker=None):
    record = json.loads((marker or project / MARKER).read_bytes())
    release = json.loads((bundle / "bundle.json").read_bytes())
    if (record["schema"] != 1 or record["bundle"] != digest(release)
            or record["generation"] != snapshot_generation(project.parent)
            or record["locks"] != [v.hex() for v in lock_digests(project)]
            or release["sources"] != sources(project) or not HEX.fullmatch(record["foundation"])
            or release["engine"] != json.loads((HERE / "leck/engine.json").read_bytes())):
        raise ValueError("Source judge and snapshot admission differ")
    return record, release


def check_release(project, bundle):
    """Check the installed controller, publisher inputs and native bundle against one admission."""
    project = project.resolve(strict=True)
    record, release = load_authority(project, bundle)
    if sources(project, project.parent / "deploy/jenkins") != release["sources"]:
        raise ValueError("Snapshot policy sources differ from the admitted bundle")
    if {n: file_digest(bundle / n).hex() for n in NATIVE} != release["binaries"]:
        raise ValueError("Native judge binaries differ from the admitted bundle")
    return authority_id(record)


def publication_files(manifest, base):
    """Publication of old receipts keeps its original checks. Bind new ones to the active authority."""
    if "source_judge" not in manifest:
        return {}
    receipt = manifest["source_judge"]
    engine = json.loads((HERE / "leck/engine.json").read_bytes())
    if (not isinstance(receipt, dict) or receipt.get("engine") != "leck" or receipt.get("version") != engine["version"]
            or not all(isinstance(receipt.get(k), str) and HEX.fullmatch(receipt[k])
                       for k in ("authority", "statement", "effective", "reference_goal", "goal"))
            or not isinstance(receipt.get("module_parts"), list) or len(receipt["module_parts"]) not in (1, 3)
            or any(not isinstance(x, str) or not HEX.fullmatch(x) for x in receipt["module_parts"])):
        raise ValueError("Invalid source judge receipt")
    bundle = Path(os.environ["GOLDBACH_LECK_BUNDLE"]).resolve(strict=True)
    authority, release = load_authority(base / "lean", bundle)
    if authority_id(authority) != receipt["authority"]:
        raise ValueError("Source judge admission changed since verification")
    return release["sources"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="op", required=True)
    for cmd, names in (("seal", ("repo", "bundle")), ("admit", ("project", "toolchain", "bundle", "output")),
                       ("check", ("project", "bundle"))):
        parser = sub.add_parser(cmd)
        for name in names:
            parser.add_argument(name, type=Path)
    args = vars(p.parse_args())
    op = args.pop("op")
    if op == "seal":
        seal(**args)
    elif op == "check":
        print(check_release(**args))
    else:
        print(admit(**args))
