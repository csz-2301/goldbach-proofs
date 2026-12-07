"""Exercise frozen catalogue goals and structural cuts with the native Goldbach judge."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def check(driver, policy, root):
    toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    statement = "let n : Nat := 0; n = n"
    commented = "let n : Nat := 0;\nn = n -- frozen parent"
    recursive = "let rec f : List Nat → Nat\n  | [] => 0\n  | _ :: xs => f xs\nf [] = 0"
    rec_eq = recursive.replace("f [] = 0", "f [] = f []")

    def reflexive_match(pattern, branches):
        term = f"(match x with {branches})"
        return f"∀ x : {pattern}, {term} = {term}"

    matched = reflexive_match("Nat", "| 0 => (1 : Nat) | _ + 1 => 2")
    sparse = reflexive_match("Ordering", "| .eq => (1 : Nat) | _ => 0")
    omega = "(⟨1, by omega⟩ : Fin 3).val = 1"
    universe = "∀ (α : Type u) (β : Type v) (a : α) (_ : β), a = a"
    polymorphic_match = ("∀ (α : Type u) (β : Type v) (a : α) (_ : β) (n : Nat), "
                         "(match n with | 0 => a | _ + 1 => a) = a")
    baseline = {"identity": hashlib.sha256(b"Init reduction fixture").hexdigest(),
                "modules": ["Init"], "search_path": []}

    def cut(first, conclusion=statement, proof="rfl"):
        return f"(_ : {first}) (_ : (3 : Nat) = 3) : (\n{conclusion}\n) := {proof}"

    cases = [
        ("Valid", "reduce", statement, cut("(2 : Nat) = 2"), None),
        ("Commented", "reduce", commented, cut("(2 : Nat) = 2"), None),
        ("FalseChild", "reduce", statement, cut("False"), "reduce-child"),
        ("DifferentConclusion", "reduce", statement, cut("(2 : Nat) = 2", "(0 : Nat) = 0"), "reduce-conclusion"),
        ("Recursive", "check", recursive, ": (0 : Nat) = 0 := rfl", None),
        ("RecursiveCut", "reduce", rec_eq, cut("(2 : Nat) = 2", rec_eq), None),
        ("MatchCut", "reduce", matched, cut("(2 : Nat) = 2", matched, "by intro; rfl"), None),
        ("SparseCut", "reduce", sparse, cut("(2 : Nat) = 2", sparse, "by intro; rfl"), None),
        ("OmegaCut", "reduce", omega, cut("(2 : Nat) = 2", omega), None),
        ("UniverseCut", "reduce", universe, ".{v, u} " + cut("(2 : Nat) = 2", universe, "by intros; rfl"), None),
        ("UniverseMatch", "reduce", polymorphic_match, ".{v, u} " + cut(
            "(2 : Nat) = 2", polymorphic_match, "by intro α β a b n; cases n <;> rfl"), None),
        ("ChangedMatch", "reduce", matched, cut("(2 : Nat) = 2", matched.replace("=> 2", "=> 3"), "by intro; rfl"),
         "reduce-conclusion"),
        ("ExtraDefinition", "reduce", rec_eq, cut("(2 : Nat) = 2", rec_eq), "reduce-extra"),
    ]
    for name, kind, expected, declaration, refusal in cases:
        (root / "expected").write_text(expected)
        module = "Conjectures.Cuts." + name
        source = root / (module.replace(".", "/") + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        extra = f"def {module}.Spare : Nat := 0\n" if name == "ExtraDefinition" else ""
        separator = "" if declaration.startswith(".{") else " "
        source.write_text(f"{extra}theorem {module}{separator}{declaration}\n")
        artifact = source.with_suffix(".olean")
        subprocess.run([toolchain / "bin/lean", f"--root={root}", "-o", artifact, source], check=True)
        inputs = {"baseline": baseline, "targets": [module], "modules": [{
            "name": module, "path": str(artifact), "sha256": [hashlib.sha256(artifact.read_bytes()).hexdigest()]}]}
        manifest = root / "modules.json"
        manifest.write_text(json.dumps(inputs))
        requests = root / "requests.jsonl"
        request = {"id": name, "theorem": module, "kind": kind}
        if name == "RecursiveCut":
            request["goal_limits"] = {"maxRecDepth": 1024, "maxHeartbeats": 600000}
        requests.write_text(json.dumps(request) + "\n")
        result = subprocess.run(
            [driver, "--authority", manifest, "--toolchain-dir", Path.cwd(), "--input-dir", root,
             "--requests", requests, root / "store"], env=dict(os.environ, LECK_WORKER=str(policy)),
            capture_output=True, text=True, timeout=60)
        assert result.returncode == (1 if refusal else 0), (name, result.stdout, result.stderr)
        _, row = map(json.loads, result.stdout.splitlines())
        assert row["id"] == name
        report = row["report"]
        if refusal:
            assert report["outcome"] == "rejected" and report["reason"].startswith(f"REJECTED ({refusal}):"), report
        else:
            assert report["code"] == "matched" and report["matches_goal"] is True, report
        if name == "Commented":
            assert report["goal_source"]["text"].endswith(f"(\n{commented}\n)")
        if "goal_limits" in request:
            assert row["reference_source"]["limits"] == report["goal_source"]["limits"] == request["goal_limits"]
            del request["goal_limits"]
            with requests.open("a") as appended:
                appended.write(json.dumps(request) + "\n")
            both = subprocess.run(result.args, env=dict(os.environ, LECK_WORKER=str(policy)),
                                  capture_output=True, text=True, timeout=60, check=True)
            default = json.loads(both.stdout.splitlines()[-1])
            assert default["report"]["code"] == "matched" and "limits" not in default["reference_source"]
            assert "limits" not in default["report"]["goal_source"]

    (root / "expected").write_text("MissingCatalogueConstant")
    failed = subprocess.run(result.args, env=dict(os.environ, LECK_WORKER=str(policy)),
                            capture_output=True, text=True, timeout=60)
    row = json.loads(failed.stdout.splitlines()[-1])
    assert failed.returncode == 2 and row["id"] == name
    assert row["report"]["outcome"] == "incomplete" and row["report"]["code"] == "reference_goal_error"
    assert row["report"]["stage"] == "goal"
    assert "MissingCatalogueConstant" in row["report"]["reason"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp))
