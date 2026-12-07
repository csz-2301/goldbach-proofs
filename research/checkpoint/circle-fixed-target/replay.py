"""Replay the six recovery certificates and the local fixed-target lemmas."""

import json
import os
import re
import subprocess
from pathlib import Path

CHECKPOINT = Path(__file__).resolve().parent
LEAN = CHECKPOINT.parents[2] / "lean"
OUTPUT = LEAN / ".lake" / "circle-fixed-target"

TRUSTED = (
    "Conjectures.Goldbach.FrontierType2B2B3ShortStep",
    "Conjectures.Goldbach.B13BilateralVaughanReduction",
    "Conjectures.Goldbach.B13NondividingResidueReduction",
    "Conjectures.Goldbach.B22ExtendedExteriorReduction",
)
B22 = (
    "B22LargeGcdArcSaving",
    "B22SmallGcdExteriorReduction",
    "B22FixedTargetReduction",
    "B22CoreWindowEnergy",
    "B22MoebiusCentering",
    "B22FixedTargetProgression",
    "B22ProgressionPoisson",
    "B22RamanujanSwitch",
    "B22EisensteinLocalAlgebra",
    "B22DensityExponents",
)
CERTIFICATES = (
    "Kernel",
    "Frozen",
    "LocalEstimates",
    "B22Determinant",
    "Splits",
    "B13Residue",
    "B23Trusted",
    "B22Exact",
    "CatalogueInterface",
    "AuditB22",
)
IMPORT = re.compile(r"^(?:(?:public|meta)\s+)*import\s+([^\s]+)", re.MULTILINE)


def build(module, root, env):
    path = Path(*module.split("."))
    source = (root / path).with_suffix(".lean")
    target = (OUTPUT / path).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    print(f"Checking {module}", flush=True)
    subprocess.run(
        [
            "lean",
            "-j",
            "1",
            "-DmaxHeartbeats=4000000",
            f"--root={root}",
            "-o",
            str(target),
            str(source),
        ],
        cwd=LEAN,
        env=env,
        check=True,
    )


def build_trusted(module, seen, env):
    if module in seen:
        return
    seen.add(module)
    path = Path(*module.split("."))
    source = (LEAN / path).with_suffix(".lean")
    if not source.is_file():
        return
    for dependency in IMPORT.findall(source.read_text(encoding="utf-8")):
        build_trusted(dependency, seen, env)
    build(module, LEAN, env)


def check_literal_recoveries(env):
    source = CHECKPOINT / "CircleFixedTarget" / "Audit.lean"
    lines = [source.read_text(encoding="utf-8"), "open Finset MeasureTheory", "set_option autoImplicit false"]
    plans = CHECKPOINT.parent.parent / "change-sets"
    for plan_file in sorted(plans.glob("circle-fixed-target-b*.json")):
        plan = json.loads(plan_file.read_text(encoding="utf-8"))
        bridge_id = plan["links"][0]["bridge"]
        statement = next(task["statement"] for task in plan["tasks"] if task["id"] == bridge_id)
        cell = plan_file.stem.rsplit("-", 1)[-1]
        lines.append(f"example : ({statement}) := CircleFixedTarget.{cell}_catalogue_bridge")
    literal = OUTPUT / "LiteralRecoveries.lean"
    literal.write_text("\n\n".join(lines) + "\n", encoding="utf-8")
    print("Checking literal catalogue recovery types", flush=True)
    subprocess.run(["lean", "-j", "1", "-DmaxHeartbeats=4000000", str(literal)],
                   cwd=LEAN, env=env, check=True)


def main():
    manifest = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    package_root = LEAN / manifest["packagesDir"]
    package_libraries = [
        package_root / pkg["name"] / ".lake" / "build" / "lib" / "lean"
        for pkg in manifest["packages"]
    ]
    if not all(path.is_dir() for path in package_libraries):
        raise SystemExit("Run lake exe cache get from lean/ before replaying the checkpoint.")
    version = subprocess.check_output(["lean", "--version"], cwd=LEAN, text=True)
    pinned = (LEAN / "lean-toolchain").read_text(encoding="ascii").strip().split(":v")[-1]
    if f"version {pinned}," not in version:
        raise SystemExit(f"Expected Lean {pinned}, got {version.strip()}")
    env = os.environ.copy()
    # Keep this package in a single root so that Lean can resolve all Conjectures modules.
    env["LEAN_PATH"] = os.pathsep.join(map(str, [OUTPUT, *package_libraries]))
    seen = set()
    for module in TRUSTED:
        build_trusted(module, seen, env)
    for module in B22:
        build(f"Conjectures.Goldbach.{module}", CHECKPOINT, env)
    for module in CERTIFICATES:
        build(f"CircleFixedTarget.{module}", CHECKPOINT, env)
    check_literal_recoveries(env)


if __name__ == "__main__":
    main()
