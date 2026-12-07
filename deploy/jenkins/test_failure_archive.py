import hashlib
import json
import os
import sqlite3
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import desk_outbox
import event_jobs
import failure_archive as archive
import formal_proof
import jenkins_dispatch
import verify_proof
from desk_verdict import DeskRefused
from leck_source import JudgeError
from prepare_proof import ProofRefused


class FailureArchiveTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = self.base / "archive"
        self.subs = self.base / "intake"
        self.head = "1" * 40
        self.bundle = self.subs / self.head
        self.bundle.mkdir(parents=True)
        self.original = b"import Mathlib\r\n-- original submission\r\n"
        (self.bundle / "proof.lean").write_bytes(self.original)
        (self.bundle / "ticket.json").write_text(json.dumps({
            "handle": "test-author", "github_uid": 12, "gap": "L-test-problem", "statement": "True",
            "source_sha256": hashlib.sha256(self.original).hexdigest(), "upload_token": "secret-from-ticket",
        }))
        self.work = self.base / "work"
        self.work.mkdir()
        self.enterContext(patch.dict(os.environ, GOLDBACH_FAILURE_ARCHIVE=str(self.root), GOLDBACH_SOURCE_JUDGE="leck"))
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        event_jobs.initialize(self.db)
        jenkins_dispatch.initialize(self.db)
        desk_outbox.initialize(self.db)
        archive.reconcile(self.db, self.subs)
        self.db.execute("INSERT INTO ci_jobs VALUES(1,'authoritative',?,0,?,'upload')",
                        (self.head, "bundle:slow:" + self.head))
        self.db.execute("INSERT INTO jenkins_dispatches VALUES(1,'proof',1,27,NULL)")
        self.db.commit()

    def capture(self):
        return archive.capture(self.db, 1, 0, self.head, self.work, self.base, self.base / "toolchain", self.subs)

    def finish(self, result):
        with self.db:
            self.db.execute("UPDATE jenkins_dispatches SET result=? WHERE job_id=1", (result,))
        archive.reconcile(self.db, self.subs)

    def record(self):
        path, = self.root.glob("*/*/job-1/failure.json")
        data = json.loads(path.read_bytes())
        self.assertEqual(path.parent.parent.name, data["observed_at"][11:13])
        self.assertEqual(path.parent.parent.parent.name, data["observed_at"][:10])
        self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        self.assertEqual(path.parent.stat().st_mode & 0o777, 0o700)
        return path.parent, data

    def test_refused_before_preparation_keeps_exact_source_after_original_cleanup(self):
        with self.capture(), patch.object(formal_proof, "precheck", side_effect=DeskRefused("expired")), \
                patch.object(formal_proof, "report_diagnostic"), self.assertRaises(ProofRefused):
            formal_proof.judge(self.db, None, 1, self.work, self.base, self.base, self.base,
                               desk_url="test", secret=b"test", submissions_dir=self.subs)
        self.assertFalse(self.bundle.exists())
        self.finish("FAILURE")
        folder, data = self.record()
        self.assertEqual((folder / "proof.lean").read_bytes(), self.original)
        self.assertEqual((folder / "proof.lean").stat().st_mode & 0o777, 0o600)
        self.assertEqual(data["verdict"], "REFUSED")
        self.assertIn("expired", data["reason"])
        self.assertEqual(data["task"]["handle"], "test-author")
        self.assertEqual(data["source_sha256"], data["task"]["source_sha256"])
        self.assertNotIn("secret-from-ticket", (folder / "failure.json").read_text())

    def test_compile_retry_keeps_both_actual_attempts_and_diagnostic(self):
        run = event_jobs.desk_run_id(self.db, 1)
        out = self.work / "output"
        out.mkdir()
        results = [(subprocess.CompletedProcess([], 137, ""), True),
                   (subprocess.CompletedProcess([], 1, "/input/Demo.lean:2:4: error: unknown identifier"), False)]
        with self.capture(), patch.object(verify_proof, "_run_container", side_effect=results), patch("os.chown"):
            verify_proof._compile_lean([], "Demo.lean", out, 3600, 16, capture=True)
            archive.rejected("source", verify_proof.ProofRejected("Lean reported a compilation error"))
            archive.remove_bundle(self.bundle)
            desk_outbox.enqueue(self.db, {"run_id": run, "run_attempt": 1, "verdict": "REJECTED"})
        self.finish("FAILURE")
        folder, data = self.record()
        self.assertEqual((data["run_id"], data["jenkins_build"], data["verdict"]), (run, 27, "REJECTED"))
        events = [json.loads(l) for l in (folder / "events.jsonl").read_text().splitlines()]
        attempts = [e for e in events if e["stage"] == "compile_exit"]
        self.assertEqual([(e["threads"], e["exit"]) for e in attempts], [(16, 137), (1, 1)])
        self.assertTrue(attempts[0]["oom_killed"])
        self.assertIn("unknown identifier", attempts[1]["diagnostic"])

    def test_kernel_error_preserves_private_stage_and_redacts_credentials(self):
        run = event_jobs.desk_run_id(self.db, 1)
        error = JudgeError("public summary")
        error.private_diagnostic = "goal_error: unknown constant Demo._proof_1; Bearer secretvalue"
        with self.assertRaises(JudgeError), self.capture():
            raise error
        self.db.execute("INSERT INTO desk_outbox(run,attempt,payload) VALUES(?,1,?)", (run, '{"verdict":"ERROR"}'))
        self.finish("FAILURE")
        _, data = self.record()
        self.assertIn("Demo._proof_1", data["reason"])
        self.assertNotIn("secretvalue", data["reason"])

    def test_dispatcher_recovers_interrupted_job_and_ignores_live_heartbeat(self):
        event_jobs.desk_run_id(self.db, 1)
        evidence = archive.Evidence(self.root, 1, 0, self.head)
        evidence.open(self.root, self.base, self.base, self.bundle)
        evidence.event("compile_start", {"threads": 16})
        desk_outbox.mark_active_job(self.db, 1)
        self.finish("ABORTED")
        self.assertFalse(list(self.root.glob("*/*/job-1/failure.json")))
        desk_outbox.clear_active_job(self.db, 1)
        archive.reconcile(self.db, self.subs)
        folder, data = self.record()
        self.assertEqual(data["verdict"], "ABORTED")
        self.assertTrue((folder / "events.jsonl").is_file())
        archive.reconcile(self.db, self.subs)
        self.assertEqual(self.record()[0], folder)

    def test_success_removes_pending_and_never_creates_failure_directory(self):
        run = event_jobs.desk_run_id(self.db, 1)
        with self.capture():
            desk_outbox.enqueue(self.db, {"run_id": run, "run_attempt": 1, "verdict": "ACCEPTED"})
        self.finish("SUCCESS")
        self.assertFalse(any(self.root.rglob("proof.lean")))
        self.assertFalse(any(self.root.rglob("failure.json")))

    def test_prestart_cancel_with_no_original_has_metadata_only_and_no_synthetic_run(self):
        (self.bundle / "proof.lean").unlink()
        self.finish("CANCELLED")
        _, data = self.record()
        self.assertIsNone(data["run_id"])
        self.assertEqual(data["source_status"], "unavailable")
        self.assertIn("No original source", data["source_note"])

    def test_failed_evidence_write_does_not_destroy_intake_or_change_verdict(self):
        run = event_jobs.desk_run_id(self.db, 1)
        with self.assertLogs(archive.LOG, level="ERROR"), patch.object(archive, "atomic", side_effect=OSError("disk full")):
            with self.capture():
                archive.remove_bundle(self.bundle)
                desk_outbox.enqueue(self.db, {"run_id": run, "run_attempt": 1, "verdict": "REJECTED"})
        self.assertTrue((self.bundle / "proof.lean").is_file())
        self.finish("FAILURE")
        folder, data = self.record()
        self.assertEqual((folder / "proof.lean").read_bytes(), self.original)
        self.assertEqual(data["verdict"], "REJECTED")
