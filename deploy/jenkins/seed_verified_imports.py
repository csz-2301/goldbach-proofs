"""Seed global import permissions from official desk records and an exact main Git tree."""

import argparse
import hashlib
import json
import sqlite3
from contextlib import closing
from pathlib import Path

from merge_proofs import GENERATED_MODULE, git_blob, path_module, proof_files, snapshot_for
from verdict_manifest import PROOF_MODULE, module_path


def export_records(directory):
    records = {}
    for path in directory.glob("*.sqlite3"):
        with closing(sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)) as db:
            if not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='verdicts'").fetchone():
                continue
            for body, in db.execute("SELECT body FROM verdicts WHERE json_extract(body,'$.verdict')='ACCEPTED'"):
                record = json.loads(body)
                manifest = record.get("manifest") or {}
                modules = records.setdefault(record["lemma_id"], {})
                if "files" in manifest:
                    modules.setdefault(record["module"], []).append({
                        "files": manifest["files"], "rests_on": manifest["rests_on"],
                    })
                else:
                    for item in manifest.get("rests_on", []):
                        name = item["module"]
                        if PROOF_MODULE.fullmatch(name) and (not record.get("module") or record["module"] == name):
                            digests = modules.setdefault(name, [])
                            if item["sha256"] not in digests:
                                digests.append(item["sha256"])
    return records


def seed(store, evidence, tree, revision):
    store = store.resolve(strict=True)
    base = (store / "current").resolve(strict=True)
    tasks = json.loads((base / "research/gaps.json").read_bytes())["gaps"]
    for desk in json.loads((base / "research/problems.json").read_bytes()).values():
        tasks.extend(desk["gaps"])
    entries = {task["id"]: task for task in tasks}
    index = {}
    for gap, modules in evidence.items():
        task = entries.get(gap)
        for module, verdicts in modules.items():
            entry = "lean/" + module_path(module)
            registered = task and task["module"] == module and task["file"] == entry
            if not PROOF_MODULE.fullmatch(module) or not (registered or GENERATED_MODULE.fullmatch(module)):
                continue
            for verdict in verdicts:
                if isinstance(verdict, str):
                    if not registered:
                        continue
                    files = {entry: (None, verdict)}
                else:
                    files = proof_files(verdict, entry)
                verified = {}
                for path, (size, digest) in files.items():
                    source = base / path
                    if source.resolve() != source or not source.is_file():
                        break
                    if size is not None and source.stat().st_size != size:
                        break
                    content = source.read_bytes()
                    if hashlib.sha256(content).hexdigest() != digest or tree.get(path) != git_blob(content):
                        break
                    verified[path_module(path)] = digest
                else:
                    index.update(verified)
    if not index:
        raise ValueError("No matching accepted and merged modules")
    with snapshot_for(store, base, revision) as stage:
        path = stage / "verified-imports.json"
        path.unlink(missing_ok=True)
        path.write_text(json.dumps(index, sort_keys=True, indent=2) + "\n", encoding="ascii")
    return len(index)


if __name__ == "__main__":
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("export").add_argument("desk_databases", type=Path)
    load = sub.add_parser("seed")
    for arg in ("store", "evidence", "tree"):
        load.add_argument(arg, type=Path)
    load.add_argument("revision")
    args = parser.parse_args()
    if args.action == "export":
        json.dump(export_records(args.desk_databases), sys.stdout)
    else:
        print(seed(args.store, json.loads(args.evidence.read_bytes()), json.loads(args.tree.read_bytes()), args.revision))
