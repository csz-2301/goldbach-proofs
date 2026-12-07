import copy
import hashlib
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import formal_proof
import leck_authority as authority
import leck_resident as resident
import leck_shadow as shadow
import leck_source as judge
import merge_proofs
import publish_leck_imports as publisher
import site_runner
import verify_proof
from verdict_manifest import build_manifest, module_path


class JudgeContract(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.module = "Conjectures.Cuts.Demo"
        self.foundation = "a" * 64
        defs = self.root / "ResearchSupport/Defs.lean"
        defs.parent.mkdir()
        defs.write_bytes(b"root")
        self.goal = "True"
        self.report = {
            "outcome": "verified", "module_outcome": "verified", "schema_version": 2,
            "code": "matched", "matches_goal": True, "module": self.module, "theorem": self.module,
            "targets": [self.module], "goal_policy": {"id": judge.POLICY, "state": "passed"},
            "goal": "1" * 64,
            "goal_source": {"format": 1, "foundation": self.foundation, "text": self.goal},
            "modules": [{"name": self.module, "state": "replayed", "replay_count": 1}],
            "policy": ["MODULES " + self.module, "DEFS ResearchSupport.Defs",
                       "ACCEPTED (check): " + self.module + "; axioms []"],
        }

    def decode(self, report, code=0, kind="check", token="id", goal_limits=None):
        row = {"line": 3, "id": token, "report": report, "reference_goal": "1" * 64,
               "effective_goal": (authority.digest(["leck.goal.application.v1", "Not", "1" * 64])
                                  if kind == "refute" else "2" * 64 if kind == "reduce" else "1" * 64),
               "reference_source": {"format": 1, "foundation": self.foundation, "text": self.goal}}
        if goal_limits:
            row["reference_source"]["limits"] = goal_limits
        stdout = json.dumps({"issued_imports": 0}) + "\n" + json.dumps(row)
        return judge.decode(subprocess.CompletedProcess("judge", code, stdout), self.module, kind,
                            self.goal, f"¬ ({self.goal})" if kind == "refute" else self.goal,
                            b"submitted", self.root, "id", self.foundation, goal_limits=goal_limits)

    def test_goal_limits_are_bound_to_both_witnesses(self):
        limits = {"maxRecDepth": 1024}
        self.report["goal_source"]["limits"] = limits
        self.assertEqual(self.decode(self.report, goal_limits=limits)[0]["rests_on"][0]["module"], self.module)
        for wrong in (None, {"maxRecDepth": 512}):
            with self.subTest(wrong=wrong), self.assertRaises(judge.JudgeError):
                self.decode(self.report, goal_limits=wrong)

    def test_fresh_checked_target_and_original_source_hashes(self):
        manifest, stats, _, _, _ = self.decode(self.report)
        self.assertEqual(manifest["rests_on"][0]["sha256"], hashlib.sha256(b"submitted").hexdigest())
        self.assertEqual(stats["target_replays"], 1)
        for key, val in (("theorem", "Other"), ("module_outcome", "incomplete"), ("matches_goal", False),
                         ("goal", "b" * 64), ("goal_policy", {"id": "other", "state": "passed"}),
                         ("goal_source", {"format": 1, "text": "True", "foundation": "b" * 64}),
                         ("modules", [{"name": self.module, "state": "reused", "replay_count": 0}])):
            with self.subTest(key=key), self.assertRaises(judge.JudgeError):
                self.decode({**self.report, key: val})
        with self.assertRaises(judge.JudgeError):
            self.decode(self.report, token="previous-attempt")

    def test_cut_descriptions_survive_lf_and_crlf_without_changing_the_source_hash(self):
        output = (f"CHILDREN 2\nCHILD 1 True\nCHILD 2 1 = 1\nMODULES {self.module}\n"
                  f"DEFS ResearchSupport.Defs\nACCEPTED (reduce): {self.module}; axioms []")
        for newline in ("\n", "\r\n"):
            source = newline.join(("-- child 1 zh: 子题一", "-- child 1 en: First child", "")).encode()
            manifest = build_manifest(output, self.module, source, lambda _: b"root", "reduce")
            self.assertEqual(manifest["child_descriptions"], [{"zh": "子题一", "en": "First child"}, None])
            self.assertEqual(manifest["rests_on"][0]["sha256"], hashlib.sha256(source).hexdigest())

    def test_release_preflight_requires_matching_controller_snapshot_and_executables(self):
        from lean_dep_cache import LOCK_FILES
        repo = self.root / "snapshot"
        project, bundle = repo / "lean", self.root / "bundle"
        project.mkdir(parents=True)
        bundle.mkdir()
        (project / "CheckLemma.lean").write_text("-- test")
        for name in LOCK_FILES:
            (project / name).write_text(name)
        for name in authority.POLICY_FILES:
            dest = repo / "deploy/jenkins" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(authority.HERE / name, dest)
        for name in authority.NATIVE:
            (bundle / name).write_text(name)
        authority.seal(repo, bundle)
        release = json.loads((bundle / "bundle.json").read_bytes())
        record = {"schema": 1, "bundle": authority.digest(release), "foundation": self.foundation,
                  "generation": authority.snapshot_generation(repo), "roots": [],
                  "locks": [v.hex() for v in authority.lock_digests(project)]}
        (project / authority.MARKER).write_text(json.dumps(record))
        self.assertEqual(authority.check_release(project, bundle), authority.authority_id(record))
        for path in (bundle / "driver", repo / "deploy/jenkins/leck/Policy.lean", project / "CheckLemma.lean"):
            original = path.read_bytes()
            with self.subTest(path=path):
                path.write_bytes(original + b"changed")
                with self.assertRaises(ValueError):
                    authority.check_release(project, bundle)
                path.write_bytes(original)

    def test_runner_checks_admission_before_accepting_jobs(self):
        with patch.dict(os.environ, GOLDBACH_SOURCE_JUDGE="leck", GOLDBACH_LECK_BUNDLE=str(self.root)), \
                patch.object(site_runner, "TRUSTED_BASE", self.root), \
                patch.object(authority, "check_release", side_effect=ValueError("admission mismatch")) as preflight, \
                patch.object(site_runner, "RunnerServer") as server:
            with self.assertRaisesRegex(ValueError, "admission mismatch"):
                site_runner.main()
            preflight.assert_called_once_with(self.root / "lean", self.root)
            server.assert_not_called()

    def prepare_folder_submission(self):
        aux = self.module + ".Aux"
        sources = {
            self.module: f"import {aux}\ntheorem {self.module} : True := helper\n".encode(),
            aux: b"import Mathlib\ntheorem helper : True := trivial\n",
        }
        files = []
        for name, source in sources.items():
            rel = module_path(name)
            path = self.root / "source" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(source)
            files.append({"path": "lean/" + rel, "sha256": hashlib.sha256(source).hexdigest(), "bytes": len(source)})
        (self.root / "manifest.json").write_text(json.dumps(files, sort_keys=True, separators=(",", ":")))
        (self.root / "proof.lean").write_bytes(sources[self.module])
        (self.root / "statement.txt").write_text(self.goal)
        (self.root / "pr.module").write_text(self.module)
        (self.root / "base-imports.txt").touch()
        (self.root / "outside-build-order.txt").touch()
        (self.root / "outside-pinned-imports.json").write_text(json.dumps(dict.fromkeys(sources, [])))
        (self.root / "submission-outside-imports.json").write_text("[]")
        (self.root / "submission-build-order.txt").write_text(f"{aux}\n{self.module}\n")
        return aux, files

    def test_folder_auxiliary_is_replayed_even_with_a_hot_cache(self):
        aux, files = self.prepare_folder_submission()
        for name in (aux, self.module):
            artifact = self.root / "compiled" / Path(module_path(name)).with_suffix(".olean")
            artifact.parent.mkdir(parents=True, exist_ok=True)
            artifact.write_text(name)
        engine = {"image": "image", "version": "0.3.5", "lean_commit": "commit"}
        admission = {"roots": [], "foundation": self.foundation, "bundle": "bundle"}
        foundation = authority.digest(["leck.foundation.v1", engine["lean_commit"], "x86_64",
                                       ["Mathlib", "ResearchSupport.Defs"], self.foundation])
        key = "b" * 64

        def run(cmd, name, seconds, on_container):
            inputs = next(flag.split(",")[1].removeprefix("source=") for flag in cmd if ",target=/request," in flag)
            request_dir = Path(inputs)
            if "/judge/leck" in cmd:
                manifest = json.loads((request_dir / "modules.json").read_bytes())
                self.assertEqual(json.loads((request_dir / "aux.json").read_bytes()), {**manifest, "targets": [aux]})
                fresh = "--fresh" in cmd
                report = {"outcome": "verified", "targets": [aux], "modules": [
                    {"name": aux, "key": key, "state": "replayed" if fresh else "reused", "replay_count": int(fresh)},
                ]}
                return subprocess.CompletedProcess(cmd, 0, json.dumps(report))
            report = copy.deepcopy(self.report)
            report["modules"].insert(0, {"name": aux, "state": "reused", "replay_count": 0, "key": key})
            report["policy"][0] = f"MODULES {aux} {self.module}"
            report["goal_source"]["foundation"] = foundation
            req = json.loads((request_dir / "request.jsonl").read_bytes())
            row = {"line": 1, "id": req["id"], "report": report, "reference_goal": report["goal"],
                   "effective_goal": report["goal"], "reference_source": report["goal_source"]}
            return subprocess.CompletedProcess(cmd, 0, '{"issued_imports":0}\n' + json.dumps(row))

        with patch.dict(os.environ, GOLDBACH_LECK_SOCKET=""), patch.object(os, "chown"), \
                patch.object(judge, "load_authority", return_value=(admission, {"engine": engine})), \
                patch.object(judge, "isolated", side_effect=run) as sandbox:
            manifest = judge.judge(self.root, self.root, self.root, "check", self.module,
                                   judge.Config(self.root, self.root), 60, "16g", emit=lambda *_a, **_kw: None)
        self.assertEqual(sandbox.call_count, 2)
        self.assertEqual(manifest["files"], files)

    def test_folder_auxiliary_compile_failure_blocks_entry_and_replay(self):
        aux, files = self.prepare_folder_submission()
        failure = subprocess.CompletedProcess("lean", 1, f"/input/{module_path(aux)}:2:1: error: invalid proof")
        with patch.dict(os.environ, GOLDBACH_SOURCE_JUDGE="checklemma", GOLDBACH_LEAN_DEP_CACHE=""), \
                patch.object(os, "chown"), patch.object(verify_proof, "check_cache"), \
                patch.object(verify_proof, "compiler_flags", return_value=[]), \
                patch.object(verify_proof, "_compile_lean", return_value=failure) as compile_lean, \
                patch.object(verify_proof, "_run_container") as replay:
            with self.assertRaises(verify_proof.ProofRejected):
                verify_proof.verify(files[0]["path"], self.root, self.root, self.root, "/dev/null")
        self.assertEqual([call.args[1] for call in compile_lean.call_args_list], [module_path(aux)])
        replay.assert_not_called()

    def test_folder_accepted_manifest_hashes_every_submitted_module(self):
        aux, files = self.prepare_folder_submission()

        def compile_lean(flags, source, out, seconds, threads, **kwargs):
            if source == module_path(self.module):
                self.assertTrue((self.root / "compiled" / Path(module_path(aux)).with_suffix(".olean")).is_file())
            (out / Path(source).with_suffix(".olean").name).write_text(source)
            return subprocess.CompletedProcess("lean", 0, "")

        output = "\n".join([f"MODULES {aux} {self.module}", *self.report["policy"][1:]])
        with patch.dict(os.environ, GOLDBACH_SOURCE_JUDGE="checklemma", GOLDBACH_LEAN_DEP_CACHE=""), \
                patch.object(os, "chown"), patch.object(verify_proof, "check_cache"), \
                patch.object(verify_proof, "compiler_flags", return_value=[]), \
                patch.object(verify_proof, "_compile_lean", side_effect=compile_lean), \
                patch.object(verify_proof, "_run_container", return_value=(subprocess.CompletedProcess("checklemma", 0, output), False)):
            manifest = verify_proof.verify(files[0]["path"], self.root, self.root, self.root, "/dev/null")
        self.assertEqual(manifest["files"], files)
        self.assertEqual(manifest["rests_on"], [{"module": aux, "sha256": files[1]["sha256"]},
                                              {"module": self.module, "sha256": files[0]["sha256"]}])

    def test_cut_parent_children_and_witness_are_bound_together(self):
        r = copy.deepcopy(self.report)
        children = ["1 = 1", "2 = 2"]
        effective = " → ".join(f"({p})" for p in children + [self.goal])
        r["goal"] = "2" * 64
        r["goal_source"]["text"] = effective
        r["inspection"] = {"inspector": judge.INSPECTOR, "module": self.module, "theorem": self.module,
                           "reference": "1" * 64, "state": "inspected", "value": children}
        r["policy"] = ["CHILDREN 2", "CHILD 1 " + children[0], "CHILD 2 " + children[1],
                       *r["policy"][:-1], f"ACCEPTED (reduce): {self.module}; axioms []"]
        self.assertEqual(self.decode(r, kind="reduce")[0]["children"], children)
        for field, wrong in (("reference", "b" * 64), ("value", children[::-1]), ("inspector", "unknown")):
            with self.subTest(field=field), self.assertRaises(judge.JudgeError):
                self.decode({**r, "inspection": {**r["inspection"], field: wrong}}, kind="reduce")

        self.goal = "let n : Nat := 0\nn = n -- frozen parent"
        wrapped = "(1 = 1) → (2 = 2) → (\nlet n : Nat := 0\nn = n -- frozen parent\n)"
        r["goal_source"]["text"] = wrapped
        manifest, _, effective_hash, _, _ = self.decode(r, kind="reduce")
        self.assertEqual(effective_hash, judge.sha(wrapped.encode()))
        r["goal_source"]["text"] = " → ".join(f"({p})" for p in [*children, self.goal])
        with self.assertRaisesRegex(judge.JudgeError, "different proposition"):
            self.decode(r, kind="reduce")

        name = "Conjectures.Cuts.Cut" + "f" * 24
        gap = {"id": "L-example", "module": name, "file": "lean/" + module_path(name), "statement": self.goal}
        manifest["source_judge"] = {"statement": judge.sha(self.goal.encode()), "effective": effective_hash}
        record = {"lemma_id": gap["id"], "kind": "cut", "module": name, "manifest": manifest}
        with patch("prepare_proof.generated_task", return_value={"gap": gap}):
            self.assertEqual(merge_proofs.resolve_record_target(record, self.root), (gap["file"], name))
            manifest["children"] = children[::-1]
            with self.assertRaisesRegex(ValueError, "proposition changed"):
                merge_proofs.resolve_record_target(record, self.root)

    def test_refutation_binds_the_operator_and_the_frozen_catalogue_proposition(self):
        r = copy.deepcopy(self.report)
        source = r.pop("goal_source")
        application = {"operator": "Not", "argument": r["goal"], "argument_source": source}
        r["goal_application"] = application
        r["goal"] = authority.digest(["leck.goal.application.v1", "Not", application["argument"]])
        r["policy"][-1] = f"ACCEPTED (refute): {self.module}; axioms []"
        _, _, effective, parent, applied = self.decode(r, kind="refute")
        self.assertEqual((effective, parent, applied), (judge.sha("¬ (True)".encode()), "1" * 64, r["goal"]))
        rejected = {**r, "outcome": "rejected", "code": "goal_mismatch", "matches_goal": False}
        with self.assertRaisesRegex(judge.JudgeRejected, "statement"):
            self.decode(rejected, 1, kind="refute")
        for report, code in ((r, 0), (rejected, 1)):
            for change in ({"goal": application["argument"]}, {"goal_source": source},
                           {"goal_application": None}, {"goal_application": {**application, "operator": "id"}},
                           {"goal_application": {**application, "argument": "f" * 64}},
                           {"goal_application": {**application, "argument_source": {**source, "text": "False"}}}):
                with self.subTest(code=code, change=change), self.assertRaises(judge.JudgeError):
                    self.decode({**report, **change}, code, kind="refute")

    def test_issuer_error_is_private_and_bound_to_the_request(self):
        report = {"outcome": "incomplete", "code": "reference_goal_error", "reason": "unknown\nconstant 'example'"}
        with self.assertRaises(judge.JudgeError) as failed:
            self.decode(report, 2)
        self.assertNotIn("example", str(failed.exception))
        self.assertEqual(failed.exception.private_diagnostic, "reference_goal_error: unknown constant 'example'")
        with self.assertRaises(judge.JudgeError) as stale:
            self.decode(report, 2, token="previous-attempt")
        self.assertIsNone(stale.exception.private_diagnostic)

    def test_resource_limits_and_incomplete_reports_do_not_refuse_a_proof(self):
        for code in (2, 124, 125, 137):
            with self.subTest(code=code), self.assertRaises(judge.JudgeError):
                self.decode({"outcome": "incomplete", "code": "request_error"}, code)
        with self.assertRaises(judge.JudgeError):
            self.decode({"outcome": "rejected", "code": "unknown_negative"}, 1)
        for data, reason in (({"code": "goal_mismatch"}, "statement"), ({"code": "unknown_theorem"}, "no-theorem"),
                             ({"code": "goal_mismatch", "axioms": ["sorryAx"]}, "sorry"),
                             ({"code": "host_inspection", "reason": "REJECTED (cut-shape): shape"}, "cut-shape")):
            with self.subTest(reason=reason), self.assertRaisesRegex(judge.JudgeRejected, reason):
                self.decode({**self.report, "outcome": "rejected", **data}, 1)

    def test_guarded_bindings_hash_each_part_and_exclude_foundation(self):
        w, compiled = self.root, self.root / "compiled"
        (w / "outside-build-order.txt").write_text("")
        (w / "base-imports.txt").write_text("ResearchSupport.Defs\n")
        (w / "statement.txt").write_text("False")
        target = compiled / Path(module_path(self.module)).with_suffix(".olean")
        target.parent.mkdir(parents=True)
        for suffix in ("", ".server", ".private"):
            Path(str(target) + suffix).write_bytes(("module" + suffix).encode())
        req = w / "req"
        req.mkdir()
        _, effective, bindings, _, token = judge.prepare(w, self.root, req, {"roots": [authority.LIB],
                                                       "foundation": self.foundation}, "refute", self.module, compiled, None)
        self.assertEqual(effective, "¬ (False)")
        self.assertEqual(len(bindings), 1)
        self.assertEqual(len(bindings[0]["sha256"]), 3)
        self.assertEqual(json.loads((req / "request.jsonl").read_bytes())["id"], token)
        Path(str(target) + ".private").unlink()
        with self.assertRaises(judge.JudgeError):
            judge.prepare(w, self.root, req, {"roots": [], "foundation": self.foundation},
                          "check", self.module, compiled, None)

    def test_shadow_preserves_guarded_import_scope_when_available(self):
        state, work = self.root / "shadow", self.root / "work"
        state.mkdir(mode=0o700)
        work.mkdir()
        (work / "compiled").mkdir()
        for name in ("proof.lean", "statement.txt", "base-imports.txt", "outside-build-order.txt"):
            (work / name).write_text("")
        with patch.dict(os.environ, GOLDBACH_LECK_SHADOW_DIR=str(state)), patch.object(subprocess, "Popen") as start:
            for guarded in (False, True):
                if guarded:
                    (work / "submission-outside-imports.json").write_text("[]")
                    (work / "outside-pinned-imports.json").write_text(json.dumps({self.module: ["Main"]}))
                shadow.submit(work, self.root, self.root, "check", self.module, [], 60, "1g", cpu_limit=2)
                spool = Path(start.call_args.args[0][-1])
                self.assertEqual(json.loads((spool / "task.json").read_text())["cpu_limit"], 2)
                for name in ("submission-outside-imports.json", "outside-pinned-imports.json"):
                    self.assertEqual((spool / name).is_file(), guarded)
                    if guarded:
                        self.assertEqual((spool / name).read_bytes(), (work / name).read_bytes())

    def test_public_import_selection_excludes_community_and_binds_split_artifacts(self):
        lib = self.root / authority.LIB
        for name in ("Main", "Statements", "Lib/A", "New/B", "Conjectures/Cut"):
            stem = lib / name
            stem.parent.mkdir(parents=True, exist_ok=True)
            for ext in (".olean", ".olean.server", ".olean.private"):
                Path(str(stem) + ext).write_text(name + ext)
        spec = publisher.public_manifest(self.root, {"foundation": self.foundation, "roots": [authority.LIB]})
        self.assertEqual(spec["targets"], ["Main"])
        self.assertEqual([b["name"] for b in spec["modules"]], ["Main", "Statements", "Lib.A", "New.B"])
        self.assertTrue(all(len(b["sha256"]) == 3 for b in spec["modules"]))

    def test_job_budget_and_readonly_archive_follow_the_actual_import_scope(self):
        name = "f" * 64
        bundle, store, archive = (self.root / n for n in ("bundle", "store", name))
        for d in (bundle, store, archive):
            d.mkdir()
        env = dict(GOLDBACH_LECK_BUNDLE=str(bundle), GOLDBACH_LECK_STORE=str(store),
                   GOLDBACH_LECK_IMPORTS=str(archive), GOLDBACH_LECK_JOBS="4")
        with patch.dict(os.environ, env):
            self.assertEqual(judge.Config.read().jobs, 4)
            cap = judge.Config.read(cpu_limit=2)
            self.assertEqual(cap.jobs, 2)
            for targets in ([], [self.module], ["Main", self.module]):
                (self.root / "imports.json").write_text(json.dumps({"targets": targets}))
                cmd = judge.command("test", self.root, self.root, self.root, cap, self.root, self.root,
                                    [], "image", 60, "16g", pin=True)
                self.assertEqual(cmd[cmd.index("--jobs") + 1], "2")
                self.assertEqual(cmd[cmd.index("--cpus") + 1], "2")
                self.assertEqual(cmd[cmd.index("--threads-per-module") + 1], "1")
                self.assertEqual("--readonly-imports" in cmd, "Main" in targets)
                if "Main" in targets:
                    self.assertIn(f"type=bind,source={archive},target=/imports,readonly", cmd)
                    self.assertEqual(cmd[cmd.index("--snapshot-id") + 1], name)
            with patch.dict(os.environ, GOLDBACH_LECK_JOBS="5"), self.assertRaises(judge.JudgeError):
                judge.Config.read()
            with patch.dict(os.environ, GOLDBACH_LECK_GOAL_MAX_HEARTBEATS="0", GOLDBACH_LECK_GOAL_MAX_REC_DEPTH="1024"):
                self.assertEqual(judge.Config.read().goal_limits, {"maxHeartbeats": 0, "maxRecDepth": 1024})
            with patch.dict(os.environ, GOLDBACH_LECK_GOAL_MAX_REC_DEPTH="-1"), self.assertRaises(judge.JudgeError):
                judge.Config.read()
            (store / name).mkdir()
            with patch.dict(os.environ, GOLDBACH_LECK_IMPORTS=str(store / name)), self.assertRaises(judge.JudgeError):
                judge.Config.read()

    def test_isolated_and_resident_judges_apply_task_limits_with_runc(self):
        for resident in (False, True):
            for jobs, memory in ((2, "16g"), (4, "48g")):
                with self.subTest(resident=resident, jobs=jobs, memory=memory):
                    config = judge.Config(self.root / "bundle", self.root / "store", jobs)
                    cmd = judge.command("test", self.root, self.root, self.root, config, self.root, self.root,
                                        [], "image", 60, memory, resident=resident)
                    for flag, value in (("--runtime", "runc"), ("--cpus", str(jobs)), ("--memory", memory),
                                        ("--memory-swap", memory), ("--pids-limit", "128")):
                        self.assertEqual(cmd[cmd.index(flag) + 1], value)

    def test_shadow_and_legacy_receipts_and_publication_fence(self):
        manifest = self.decode(self.report)[0]
        public = shadow.decision(manifest)
        self.assertTrue(shadow.compare(public, lambda: {**manifest, "source_judge": {}})["match"])
        self.assertFalse(shadow.compare(["rejected", "statement"], lambda: manifest)["match"])
        self.assertEqual(authority.publication_files(manifest, self.root), {})
        marker = {"generation": "a", "roots": [], "bundle": "b"}
        version = json.loads((authority.HERE / "leck/engine.json").read_bytes())["version"]
        provenance = {"engine": "leck", "version": version, "module_parts": ["0" * 64],
                      "authority": authority.authority_id(marker),
                      **{k: "1" * 64 for k in ("goal", "reference_goal", "effective", "statement")}}
        manifest["source_judge"] = provenance
        with patch.dict(os.environ, GOLDBACH_LECK_BUNDLE=str(self.root)), patch.object(authority, "load_authority",
                    return_value=({**marker, "generation": "local clone"}, {"sources": {"lean/CheckLemma.lean": "x"}})):
            self.assertIn("lean/CheckLemma.lean", authority.publication_files(manifest, self.root))
            provenance["authority"] = "f" * 64
            with self.assertRaisesRegex(ValueError, "admission changed"):
                authority.publication_files(manifest, self.root)

    def test_selected_engine_cannot_be_replaced_by_the_elastic_legacy_hook(self):
        with patch.object(formal_proof, "verify", return_value="elastic"), \
                patch.object(formal_proof.verify_proof, "verify", return_value="local"):
            for mode, expected in (("checklemma", "elastic"), ("shadow", "local"), ("leck", "local")):
                with patch.dict(os.environ, GOLDBACH_SOURCE_JUDGE=mode):
                    self.assertEqual(formal_proof.source_verify(), expected)

    def test_publication_rechecks_the_current_assigned_statement(self):
        name = "Conjectures.Cuts.Refute" + "f" * 24
        path = "lean/" + module_path(name)
        stmt = "∀ n : Nat, n = 0"
        gap = {"id": "L-example", "module": name, "file": path, "statement": stmt}
        record = {"lemma_id": gap["id"], "kind": "refute", "module": name,
                  "manifest": {"source_judge": {"statement": judge.sha(stmt.encode()),
                                                "effective": judge.sha(f"¬ ({stmt})".encode())}}}
        with patch("prepare_proof.generated_task", return_value={"gap": gap}):
            self.assertEqual(merge_proofs.resolve_record_target(record, self.root), (path, name))
            gap["statement"] = "True"
            with self.assertRaisesRegex(ValueError, "proposition changed"):
                merge_proofs.resolve_record_target(record, self.root)

    def test_resident_read_observes_cancellation_disconnect_and_limits(self):
        a, b = socket.socketpair()
        self.addCleanup(a.close)
        self.addCleanup(b.close)
        deadline = time.monotonic() + 2
        resident.write_line(b, {"id": 1})
        self.assertEqual(resident.read_line(a.fileno(), deadline, 128), {"id": 1})
        cancelled = threading.Event()
        cancelled.set()
        with self.assertRaises(judge.JudgeCancelled):
            resident.read_line(a.fileno(), deadline, 128, cancelled=cancelled)
        b.sendall(b"123456\n")
        with self.assertRaises(judge.JudgeError):
            resident.read_line(a.fileno(), deadline, 4)

    def test_resident_idle_poll_leaves_a_healthy_worker_available(self):
        with patch.object(resident.Config, "read", return_value=judge.Config(self.root, self.root)):
            slot = resident.Slot(SimpleNamespace())

        def healthy_poll():
            self.assertTrue(slot.lock.acquire(blocking=False), "request reported busy during idle poll")
            slot.lock.release()
            return None

        slot.proc = SimpleNamespace(poll=healthy_poll)
        slot.until = time.monotonic() + 60
        slot.idle()

        slot.until = 0
        with patch.object(slot, "stop") as stop:
            with slot.lock:
                slot.idle()
            stop.assert_not_called()
            slot.idle()
            stop.assert_called_once_with()

    def test_resident_replaces_same_named_artifacts_between_requests(self):
        snapshots = self.root / "snapshots"
        project = snapshots / "revision/lean"
        project.mkdir(parents=True)
        inputs = self.root / "request"
        compiled = self.root / "sealed/Conjectures/Cuts"
        inputs.mkdir()
        compiled.mkdir(parents=True)
        (inputs / "modules.json").write_text("{}")
        (inputs / "expected").write_text("True")
        record = {"roots": [], "bundle": "frozen"}
        args = SimpleNamespace(snapshots=snapshots, admission=None, max_requests=5, state=self.root,
                               toolchain=self.root, idle_seconds=90)
        driver = self.root / "driver.py"
        driver.write_text("import json,sys,pathlib\nprint(json.dumps({'issued_imports':0}), flush=True)\n"
                          "for i,s in enumerate(sys.stdin, 1):\n"
                          " print(json.dumps({'line':i,'id':json.loads(s)['id'],'report':{'outcome':'verified',"
                          "'observed':pathlib.Path(sys.argv[1]).read_text()}}),flush=True)\n")
        msg = {"project": str(project), "compiled": str(compiled.parents[1]), "inputs": str(inputs),
               "authority": authority.authority_id(record), "seconds": 30, "memory": "16g"}
        def native(_name, _project, sealed, *_args, **kwargs):
            return [sys.executable, str(driver), str(sealed / "Conjectures/Cuts/Demo.olean")]
        with patch.object(resident.Config, "read", return_value=judge.Config(self.root, self.root)), \
                patch.object(resident, "load_authority", return_value=(record, {"engine": {"image": "test"}})), \
                patch.object(resident, "command", side_effect=native) as starts, patch.object(os, "chown"):
            slot = resident.Slot(args)
            # Keep the real peer open throughout both operations.
            a, b = socket.socketpair()
            with a, b:
                try:
                    for i, data in enumerate(("first", "second"), 1):
                        (compiled / "Demo.olean").write_text(data)
                        (inputs / "request.jsonl").write_text(json.dumps({"id": data}))
                        result = slot.evaluate(msg, a.fileno())
                        self.assertEqual(result["row"]["line"], i)
                        self.assertEqual(result["row"]["report"]["observed"], data)
                    self.assertEqual(starts.call_count, 1)
                finally:
                    slot.stop()


if __name__ == "__main__":
    unittest.main()
