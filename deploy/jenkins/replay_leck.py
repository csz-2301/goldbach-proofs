"""Compare the two source judges on a previously guarded task, without issuing a production verdict."""

import argparse
import json
import os
import shutil
import tempfile
from pathlib import Path

from leck_source import JUDGE_UID
from verify_proof import ProofRejected, verify
from verdict_manifest import PROOF_MODULE, module_path


INPUTS = ("proof.lean", "statement.txt", "pr.module", "task.kind", "base-imports.txt", "outside-build-order.txt")
OPTIONAL = ("outside-pinned-imports.json", "submission-outside-imports.json")


def replay(args):
    state = args.state.resolve()
    state.mkdir(mode=0o700, exist_ok=True)
    if state.stat().st_uid != os.geteuid() or state.stat().st_mode & 0o077:
        raise ValueError("Use a private controller-owned replay directory")
    marker = state / ".goldbach-offline-replay"
    if not marker.is_file():
        if any(state.iterdir()):
            raise ValueError("Initialize in an empty replay directory")
        marker.touch(exist_ok=False)
    store = state / "kernel"
    store.mkdir(exist_ok=True)
    os.chown(store, JUDGE_UID, JUDGE_UID)
    cache = state / "compiled-cache"
    cache.mkdir(exist_ok=True)
    os.environ.update(GOLDBACH_SOURCE_JUDGE="compare", GOLDBACH_LECK_BUNDLE=str(args.bundle.resolve()),
                      GOLDBACH_LECK_STORE=str(store), GOLDBACH_LEAN_DEP_CACHE=str(cache),
                      GOLDBACH_KERNEL_REPLAY="on", GOLDBACH_LECK_JOBS=str(args.jobs))
    # Never borrow a running controller's session or publish into its store.
    os.environ.pop("GOLDBACH_LECK_SOCKET", None)
    receipt = json.loads(args.receipt.read_bytes()) if args.receipt else None
    with tempfile.TemporaryDirectory(prefix="attempt-", dir=state) as tmp:
        work = Path(tmp)
        for name in INPUTS + OPTIONAL:
            src = args.case / name
            if name in INPUTS or src.is_file():
                shutil.copyfile(src, work / name)
        module = (work / "pr.module").read_text().strip()
        kind = (work / "task.kind").read_text().strip()
        if not PROOF_MODULE.fullmatch(module) or (receipt and (
                receipt.get("module", module) != module or receipt.get("kind", "prove") != kind)):
            raise ValueError("Archived task selector mismatch")
        try:
            manifest = verify("lean/" + module_path(module), work, args.snapshot.resolve() / "lean",
                              args.toolchain.resolve(), args.ownership.resolve(), leck_admission=args.admission,
                              resource_cap=(args.jobs, 24))
            verdict = "ACCEPTED"
        except ProofRejected as exc:
            if not (work / "compiled" / Path(module_path(module)).with_suffix(".olean")).is_file():
                raise ValueError("Compilation stopped before the source judges could be compared") from exc
            verdict, manifest = "REJECTED", None
        if receipt and (receipt["verdict"] != verdict or receipt["manifest"] != manifest):
            raise ValueError("Replay differs from the archived verdict or manifest")
        print(json.dumps({"module": module, "kind": kind, "verdict": verdict, "archived_match": bool(receipt)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("case", "snapshot", "bundle", "state", "toolchain", "ownership"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--admission", type=Path, help="private admission of the exact frozen snapshot")
    parser.add_argument("--receipt", type=Path, help="original signed-controller record exported read-only")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1,
                        help="CPU limit and maximum concurrent Leck modules per replay (default 1)")
    replay(parser.parse_args())
