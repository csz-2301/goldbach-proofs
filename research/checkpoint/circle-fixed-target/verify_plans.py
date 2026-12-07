"""Audit the six frozen parents, proposal graph, and emitted catalogue leaves."""

import argparse
import hashlib
import json
import re
import subprocess
from graphlib import TopologicalSorter
from pathlib import Path

from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[3]
RESEARCH = ROOT / "research"
ROUTE = RESEARCH / "problems/goldbach/routes/frontier-type2-dyadic-matrix/tasks"
LEAN = Path(__file__).resolve().parent / "CircleFixedTarget"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest(statement):
    return hashlib.sha256(statement.encode("utf-8")).hexdigest()


def prop_definitions(filename, pattern):
    source = (LEAN / filename).read_text(encoding="utf-8")
    definitions = re.findall(rf"^def ({pattern}) : Prop :=\n(.*?)(?=\n\n)", source, re.M | re.S)
    return {" ".join(formula.split()): name for name, formula in definitions}


def check_plan(plan_file, validator, live, catalogue, frozen, published, interface):
    plan = read(plan_file)
    validator.validate(plan)
    baseline = json.loads(subprocess.check_output(
        ["git", "show", f'{plan["base_revision"]}:research/gaps.json'], cwd=ROOT,
    ))
    old = {gap["id"]: gap for gap in baseline["gaps"]}
    parent = plan["parent"]["id"]
    statement = old[parent]["statement"]
    assert digest(statement) == plan["parent"]["statement_sha256"], parent
    assert catalogue[parent]["statement"] == statement, parent
    lean_parent = frozen[" ".join(statement.split())]
    if live is not None:
        parent_live = live[parent]
        assert parent_live["proved"] is False, parent
        assert (parent_live.get("statement_sha256") or digest(parent_live["statement"])) == digest(statement), parent

    graph = {key: set(value.get("depends_on", [])) for key, value in old.items()}
    statements = {key: value["statement"] for key, value in old.items()}
    tasks = {task["id"]: task for task in plan["tasks"]}
    assert len(tasks) == len(plan["tasks"]), plan_file
    for key, task in tasks.items():
        assert key not in old and task["statement"] not in statements.values(), key
        assert all(dep in old or dep in tasks for dep in task["depends_on"]), key
        if live is not None and key in live:
            item = live[key]
            assert (item.get("statement_sha256") or digest(item["statement"])) == digest(task["statement"]), key
        graph[key] = set(task["depends_on"])
        statements[key] = task["statement"]

    link, = plan["links"]
    assert link["kind"] == "sufficient_reduction" and link["output"] == parent, parent
    bridge = link["bridge"]
    inputs = link["inputs"]
    assert set(tasks) == set((*inputs, bridge)) and bridge not in inputs, parent
    assert statements[bridge] == " → ".join(f"({statements[key]})" for key in [*inputs, parent]), parent
    assert bridge not in catalogue, bridge
    lean_inputs = [published[" ".join(statements[key].split())] for key in inputs]
    lean_type = " → ".join((*lean_inputs, f"Frozen.{lean_parent}"))
    assert f"theorem {lean_parent.lower()}_catalogue_bridge :\n    {lean_type} :=" in interface, parent
    for key in inputs:
        candidate = tasks[key]
        source = read(ROUTE / f"{key}.json")
        for field in ("statement", "plain_statement", "brief", "depends_on", "parallel", "program"):
            assert candidate[field] == source[field] == catalogue[key][field], (key, field)
    graph[parent].update((*inputs, bridge))
    tuple(TopologicalSorter(graph).static_order())
    print(f"{parent}: {len(inputs)} leaves and one literal recovery type")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, help="optional live catalogue-status JSON")
    args = parser.parse_args()
    live = None
    if args.snapshot:
        snapshot = read(args.snapshot)
        live = {gap["id"]: gap for gap in snapshot["gaps"]}
        print(f'Live revision: {snapshot["catalogue_revision"]}')
    catalogue = {gap["id"]: gap for gap in read(RESEARCH / "gaps.json")["gaps"]}
    validator = Draft202012Validator(read(RESEARCH / "schema/change-set.v1.json"))
    plans = sorted((RESEARCH / "change-sets").glob("circle-fixed-target-b*.json"))
    assert len(plans) == 6, "expected the six Type-II plans"
    frozen = prop_definitions("Frozen.lean", "B[0-9]+")
    published = prop_definitions("CatalogueInterface.lean", "Published[A-Za-z0-9]+")
    interface = (LEAN / "CatalogueInterface.lean").read_text(encoding="utf-8")
    for plan in plans:
        check_plan(plan, validator, live, catalogue, frozen, published, interface)


if __name__ == "__main__":
    main()
