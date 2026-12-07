"""Build an accepted verdict manifest from the separate trusted verifier result."""

import hashlib
import json
import re
from pathlib import Path

MODULE = re.compile(
    r"(?:ResearchSupport|Conjectures)(?:\.[A-Za-z][A-Za-z0-9_]*)+"
    r"|(?:Lib|New)(?:\.[A-Za-z][A-Za-z0-9_]*)+|Main|Statements"
)
PROOF_MODULE = re.compile(r"Conjectures(?:\.[A-Z][A-Za-z0-9]*){2,}")
# The completed GRH adaptation is built as modules of the pinned package from this directory
# (lean/lakefile.toml). The compact edition and Challenge.lean are not modules of the package.
GRH_SRC = "Migrated/lsernau/grh-lean/grh_show_term/src"
GRH_MODULE = re.compile(r"(?:Lib|New)(?:\.[A-Za-z][A-Za-z0-9_]*)+|Main|Statements")


def module_path(module):
    return module.replace(".", "/") + ".lean"


def cut_goal_text(children, statement):
    """Reconstruct the witnessed text from Leck's GoalSource::implication_text."""
    if not children:
        return statement

    def grouped(term):
        if "\n" in term or "--" in term:
            return f"(\n{term}\n)"
        return f"({term})"

    return " → ".join(grouped(term) for term in (*children, statement))


def trusted_source(project, module):
    """The source file of a trusted module inside the prepared project."""
    root = Path(project) / GRH_SRC if GRH_MODULE.fullmatch(module) else Path(project)
    return root / module_path(module)


def build_manifest(output, module, proof, read_trusted_source, kind="check", *, work=None):
    lines = output.splitlines()
    if kind not in {"check", "refute", "reduce"} or not lines or not lines[-1].startswith(f"ACCEPTED ({kind}): {module};"):
        raise ValueError("Verifier did not accept the expected module")

    def modules(label):
        rows = [line.split()[1:] for line in lines if line.startswith(label + " ")]
        if len(rows) != 1 or not rows[0] or not all(MODULE.fullmatch(name) for name in rows[0]):
            raise ValueError(f"Invalid verifier {label} list")
        return rows[0]

    rests_on = modules("MODULES")
    if module not in rests_on:
        raise ValueError("Verifier did not list the submitted proof")
    submitted = {module: hashlib.sha256(proof).hexdigest()}
    manifest_path = work / "manifest.json" if work is not None else None
    files = json.loads(manifest_path.read_bytes()) if manifest_path is not None and manifest_path.is_file() else []
    if len(files) > 1:
        submitted = {}
        for item in files:
            path = item["path"].removeprefix("lean/")
            name = path.removesuffix(".lean").replace("/", ".")
            source = proof if name == module else (work / "source" / path).read_bytes()
            digest = hashlib.sha256(source).hexdigest()
            if digest != item["sha256"]:
                raise ValueError(f"Submission source hash differs from the manifest for {name}")
            submitted[name] = digest
        if module not in submitted or not submitted.keys() <= set(rests_on):
            raise ValueError("Verifier did not list every submitted module")

    def manifest_entries(names):
        return [
            {"module": name, "sha256": (submitted[name] if name in submitted
                                        else hashlib.sha256(read_trusted_source(name)).hexdigest())}
            for name in names
        ]

    manifest = {"rests_on": manifest_entries(rests_on), "defs": manifest_entries(modules("DEFS"))}
    if len(files) > 1:
        manifest["files"] = files
    child_lines = [line for line in lines if line.startswith("CHILD")]
    if kind == "reduce":
        n = len(child_lines) - 1
        if not 2 <= n <= 4 or child_lines[0] != f"CHILDREN {n}":
            raise ValueError("Invalid number of verified premises")
        children = []
        for i, line in enumerate(child_lines[1:], 1):
            prefix = f"CHILD {i} "
            if not line.startswith(prefix) or not 0 < len(line[len(prefix):]) <= 2000:
                raise ValueError("Invalid verified premise")
            children.append(line[len(prefix):])
        manifest["children"] = children
        descriptions = [{} for _ in children]
        for match in re.finditer(r"^-- child ([1-4]) (zh|en): ([^\r\n]{1,500})\r?$", proof.decode(), re.MULTILINE):
            position, lang, words = match.groups()
            if int(position) <= n:
                descriptions[int(position) - 1][lang] = words.strip()
        if any(d.keys() == {"zh", "en"} and all(d.values()) for d in descriptions):
            manifest["child_descriptions"] = [
                d if d.keys() == {"zh", "en"} and all(d.values()) else None for d in descriptions
            ]
    elif child_lines:
        raise ValueError("Unexpected reduction premises")
    return manifest
