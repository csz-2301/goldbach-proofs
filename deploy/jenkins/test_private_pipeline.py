import base64
import gzip
import hashlib
import hmac
import http.client
import importlib.util
import io
import json
import os
import sqlite3
import struct
import subprocess
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from http.server import ThreadingHTTPServer
from pathlib import Path
from threading import Barrier, BoundedSemaphore, Thread
from unittest.mock import MagicMock, patch

import event_jobs
import jenkins_dispatch
import merge_proofs
from formal_proof import judge
from prepare_proof import ProofRefused
from verify_proof import ProofRejected

_WEBHOOK_SPEC = importlib.util.spec_from_file_location(
    "receive_webhook_mod",
    Path(__file__).resolve().with_name("receive-webhook.py"),
)
receive_webhook = importlib.util.module_from_spec(_WEBHOOK_SPEC)
_WEBHOOK_SPEC.loader.exec_module(receive_webhook)

SECRET = b"desk-secret-32-bytes-minimum-key!!"


def make_upload_ticket(secret, payload):
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    enc = base64.urlsafe_b64encode(raw).decode("ascii").rstrip("=")
    sig = hmac.new(secret, enc.encode("ascii"), hashlib.sha256).hexdigest()
    return f"{enc}.{sig}"


class PrivateSubmissionPipelineTests(unittest.TestCase):
    def test_concurrent_upload_retries_accept_long_tickets_and_enqueue_once(self):
        from deploy.desk import sign_upload_ticket

        lean_bytes = b"import Mathlib\ntheorem Conjectures.Goldbach.Demo : True := trivial\n"
        ticket_data = {
            "v": 1,
            "submission_id": "b" * 40,
            "source_sha256": hashlib.sha256(lean_bytes).hexdigest(),
            "statement": "∀ n : ℕ, " * 900 + "True",
            "expires_at": int(time.time()) + 600,
        }
        ticket_data.update(shared_rewards=True, gap="L-goldbach-demo")
        tickets = (make_upload_ticket(SECRET, ticket_data), sign_upload_ticket(SECRET, ticket_data))
        self.assertGreater(len(tickets[0]), 4096)
        self.assertLess(len(tickets[1]), 4096)
        bundle = receive_webhook.pack_submission_bundle(lean_bytes)
        with tempfile.TemporaryDirectory() as folder:
            server = ThreadingHTTPServer(("127.0.0.1", 0), receive_webhook.Receiver)
            server.desk_secret = SECRET
            server.submissions_dir = Path(folder) / "submissions"
            server.database = str(Path(folder) / "queue.sqlite3")
            with sqlite3.connect(server.database) as db:
                event_jobs.initialize(db)
            worker = Thread(target=server.serve_forever, daemon=True)
            worker.start()
            destination = server.submissions_dir / ticket_data["submission_id"]
            barrier = Barrier(2, timeout=10)
            rename = Path.rename

            def concurrent_rename(stage, target):
                if target == destination:
                    # Both requests have observed that the destination is absent.
                    barrier.wait()
                return rename(stage, target)

            def upload(ticket):
                conn = http.client.HTTPConnection(*server.server_address, timeout=15)
                try:
                    conn.request("PUT", "/submissions/upload", bundle,
                                 {"X-Goldbach-Upload-Ticket": ticket})
                    response = conn.getresponse()
                    return response.status, json.loads(response.read())
                finally:
                    conn.close()

            try:
                with patch.object(Path, "rename", concurrent_rename):
                    with ThreadPoolExecutor(max_workers=2) as pool:
                        responses = list(pool.map(upload, tickets))
                for status, body in responses:
                    self.assertEqual(status, 202)
                    self.assertTrue(body["accepted"])
                    self.assertEqual(body["submission_id"], ticket_data["submission_id"])
                self.assertEqual((destination / "proof.lean").read_bytes(), lean_bytes)
                self.assertEqual(json.loads((destination / "ticket.json").read_text(encoding="utf-8")), ticket_data)
                self.assertEqual(list(server.submissions_dir.glob(".stage-*")), [])
                with sqlite3.connect(server.database) as db:
                    jobs = db.execute("SELECT kind, sha, trigger FROM ci_jobs").fetchall()
                    events = []
                    def post(action, body):
                        events.append((action, body))
                        return {"stored": True}
                    event_jobs.sync_reward_intake(db, post)
                    event_jobs.sync_reward_intake(db, post)
                    self.assertEqual([e[0] for e in events], ["reward-receipt", "reward-cutoff", "reward-cutoff"])
                    self.assertLessEqual(events[0][1]["received_at"], events[1][1]["through"])
                self.assertEqual(jobs, [("authoritative", "b" * 40, "bundle:slow:" + "b" * 40)])
            finally:
                server.shutdown()
                worker.join()
                server.server_close()

    def upload_directory(self, *, bad_digest=False, over_limit=False):
        entry = "lean/Conjectures/Goldbach/Demo.lean"
        helper = "lean/Conjectures/Goldbach/Demo/Aux.lean"
        sources = {entry: b"import Conjectures.Goldbach.Demo.Aux\ntheorem Conjectures.Goldbach.Demo : True := trivial\n",
                   helper: b"def helper : Nat := 1\n"}
        frame = bytearray(b"GBDL\x02" + struct.pack("<I", len(sources)))
        files = []
        for path, source in sources.items():
            digest = hashlib.sha256(source).digest()
            files.append({"path": path, "bytes": len(source), "sha256": digest.hex()})
            encoded = path.encode()
            size = 2 * 1024 * 1024 + 1 if over_limit else len(source)
            frame += struct.pack("<I", len(encoded)) + encoded + digest + struct.pack("<I", size) + source
        manifest = json.dumps(files, sort_keys=True, separators=(",", ":")).encode()
        ticket = {"v": 2, "kind": "prove", "file": entry, "submission_id": "c" * 40,
                  "source_sha256": "0" * 64 if bad_digest else hashlib.sha256(manifest).hexdigest(),
                  "kproof_sha256": None, "expires_at": int(time.time()) + 600}
        with tempfile.TemporaryDirectory() as folder:
            receiver = object.__new__(receive_webhook.Receiver)
            receiver.server = MagicMock(desk_secret=SECRET, submissions_dir=Path(folder) / "submissions",
                                        database=str(Path(folder) / "queue.sqlite3"))
            receiver.connection = MagicMock()
            receiver.respond_json = MagicMock()
            receiver.path = "/submissions/upload"
            body = gzip.compress(frame)
            receiver.headers = {"Content-Length": str(len(body)),
                                "X-Goldbach-Upload-Ticket": make_upload_ticket(SECRET, ticket)}
            for _ in range(1 if bad_digest or over_limit else 2):
                receiver.rfile = io.BytesIO(body)
                receiver.do_PUT()
                self.assertEqual(receiver.respond_json.call_args.args[0],
                                 422 if bad_digest else 413 if over_limit else 202)
            with sqlite3.connect(receiver.server.database) as db:
                event_jobs.initialize(db)
                jobs = db.execute("SELECT trigger FROM ci_jobs").fetchall()
            if bad_digest or over_limit:
                self.assertEqual(list(receiver.server.submissions_dir.iterdir()), [])
                self.assertEqual(jobs, [])
            else:
                dest = receiver.server.submissions_dir / ticket["submission_id"]
                self.assertEqual(list(receiver.server.submissions_dir.iterdir()), [dest])
                self.assertEqual({str(p.relative_to(dest)) for p in dest.rglob("*") if p.is_file()},
                                 {"ticket.json", "manifest.json", *sources})
                self.assertEqual((dest / "manifest.json").read_bytes(), manifest)
                for path, source in sources.items():
                    self.assertEqual((dest / path).read_bytes(), source)
                for path in [dest, *dest.rglob("*")]:
                    self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
                self.assertEqual(jobs, [("bundle:slow:" + ticket["submission_id"],)])

    def test_directory_upload_stages_exact_files_and_enqueues_once(self):
        self.upload_directory()

    def test_directory_upload_rejects_bad_digest_or_size_without_staging(self):
        self.upload_directory(bad_digest=True)
        self.upload_directory(over_limit=True)

    def test_shared_job_retry_uses_first_receipt_and_is_enqueued_once(self):
        import desk_outbox
        from contextlib import closing
        with closing(sqlite3.connect(":memory:")) as db:
            event_jobs.initialize(db)
            desk_outbox.initialize(db)
            head = "a" * 40
            with db:
                db.execute("INSERT INTO ci_jobs VALUES(1,'authoritative',?,0,?,?)",
                           (head, "bundle:fast:" + head, "upload:" + head))
                db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,1)",
                           (head, "L-test", "f"*64, 100))
                db.execute("INSERT INTO desk_runs VALUES(1,123)")
                body = json.dumps({"verdict":"ERROR","run_id":123,"pr":0,"head_sha":head}).encode()
                db.execute("INSERT INTO desk_outbox(run,attempt,payload) VALUES (123,1,?)", (body,))
            with patch.object(desk_outbox, "signed_post"):
                desk_outbox.drain(db, "https://desk.example/api/verdict", SECRET)
                desk_outbox.drain(db, "https://desk.example/api/verdict", SECRET)
            self.assertEqual(db.execute("SELECT count(*) FROM ci_jobs").fetchone()[0], 2)
            self.assertEqual(event_jobs.receipt_payload(db, 2)["received_at"], 100)

    def test_shared_job_retries_are_capped_and_survive_since_horizon(self):
        import desk_outbox
        from contextlib import closing
        with closing(sqlite3.connect(":memory:")) as db:
            event_jobs.initialize(db)
            desk_outbox.initialize(db)
            db.execute("CREATE TABLE jenkins_dispatches (job_id INTEGER PRIMARY KEY, jenkins_job TEXT, queue_id INT, build_number INT, result TEXT)")
            head = "c" * 40
            with db:
                db.execute("INSERT INTO ci_jobs VALUES(1,'authoritative',?,0,?,?)",
                           (head, "bundle:fast:" + head, "upload:" + head))
                db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,1)",
                           (head, "L-test", "f" * 64, 100))
            for _ in range(desk_outbox.MAX_SHARED_RETRIES + 2):
                job_id = db.execute("SELECT max(id) FROM ci_jobs").fetchone()[0]
                with db:
                    db.execute("INSERT OR IGNORE INTO jenkins_dispatches VALUES(?,'auth',1,1,'FAILURE')", (job_id,))
                desk_outbox.enqueue_runner_failures(db, since=9_999_999_999_999)
                with patch.object(desk_outbox, "signed_post"):
                    desk_outbox.drain(db, "https://desk.example/api/verdict", SECRET)
            # 1 initial job + MAX_SHARED_RETRIES retries, then marked refused instead of looping forever.
            self.assertEqual(db.execute("SELECT count(*) FROM ci_jobs").fetchone()[0], 1 + desk_outbox.MAX_SHARED_RETRIES)
            self.assertEqual(db.execute("SELECT count(*) FROM proof_refusals").fetchone()[0], 1)

        # A shared-reward job whose run_id predates the 3-hour `since` window is still reconciled.
        with closing(sqlite3.connect(":memory:")) as db:
            event_jobs.initialize(db)
            desk_outbox.initialize(db)
            db.execute("CREATE TABLE jenkins_dispatches (job_id INTEGER PRIMARY KEY, jenkins_job TEXT, queue_id INT, build_number INT, result TEXT)")
            head = "d" * 40
            old_run = 1_000_000_000_000
            with db:
                db.execute("INSERT INTO ci_jobs VALUES(1,'authoritative',?,0,?,?)",
                           (head, "bundle:slow:" + head, "upload:" + head))
                db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,1)",
                           (head, "L-test", "f" * 64, 100))
                db.execute("INSERT INTO desk_runs VALUES(1, ?)", (old_run,))
                db.execute("INSERT INTO jenkins_dispatches VALUES(1,'auth',1,1,'ABORTED')")
            desk_outbox.enqueue_runner_failures(db, since=old_run + 4 * 3600 * 1_000_000)
            self.assertEqual(db.execute("SELECT count(*) FROM desk_outbox").fetchone()[0], 1)

    def test_sync_reward_intake_quarantines_409_and_preserves_503_watermark(self):
        from contextlib import closing
        from urllib.error import HTTPError
        with closing(sqlite3.connect(":memory:")) as db:
            event_jobs.initialize(db)
            with db:
                for idx, ch in ((1, "1"), (2, "2")):
                    sub = ch * 40
                    db.execute("INSERT INTO ci_jobs VALUES(?,'authoritative',?,0,?,?)",
                               (idx, sub, "bundle:slow:" + sub, "upload:" + sub))
                    db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,?)",
                               (sub, "L-test", "f" * 64, 100 + idx, idx))
            seen = []
            def post_409(action, payload):
                seen.append((action, payload.get("submission")))
                if payload.get("submission") == "1" * 40:
                    raise HTTPError("https://desk.example/reward-receipt", 409, "Conflict", {}, None)
                return {"stored": True}
            with self.assertLogs(level="ERROR"):
                event_jobs.sync_reward_intake(db, post_409)
            self.assertEqual(seen, [("reward-receipt", "1" * 40), ("reward-receipt", "2" * 40), ("reward-cutoff", None)])
            self.assertEqual(db.execute("SELECT delivered FROM reward_intake ORDER BY seq").fetchall(), [(-1,), (1,)])

            # The worker retries a quarantined receipt using a different CI job for the same upload.
            with db:
                db.execute("INSERT INTO ci_jobs VALUES(3,'authoritative',?,0,'retry','upload:1')", ("1" * 40,))
                db.execute("CREATE TABLE proof_refusals(job_id INTEGER PRIMARY KEY, reason TEXT NOT NULL)")
                db.execute("INSERT INTO proof_refusals VALUES (3,'missing bundle')")
            with self.assertLogs(level="ERROR"):
                event_jobs.sync_reward_intake(db, post_409)
            resent = []
            def acknowledge(action, payload):
                resent.append((action, payload))
                return {"stored": True}
            event_jobs.deliver_reward_receipt(db, 3, acknowledge)
            event_jobs.sync_reward_intake(db, acknowledge)
            self.assertEqual([action for action, _ in resent], ["reward-receipt", "reward-receipt", "reward-cutoff"])
            self.assertTrue(resent[1][1]["refused"])
            self.assertEqual(db.execute("SELECT delivered,refusal_delivered FROM reward_intake WHERE seq=1").fetchone(), (1, 1))

        # Transient 503 must NOT quarantine the row or advance reward-cutoff.
        with closing(sqlite3.connect(":memory:")) as db:
            event_jobs.initialize(db)
            with db:
                db.execute("INSERT INTO ci_jobs VALUES(1,'authoritative',?,0,?,?)",
                           ("3" * 40, "bundle:slow:" + "3" * 40, "upload:3"))
                db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,1)",
                           ("3" * 40, "L-test", "f" * 64, 200))
            seen = []
            def post_503(action, payload):
                seen.append(action)
                raise HTTPError("https://desk.example/reward-receipt", 503, "Unavailable", {}, None)
            with self.assertRaises(HTTPError):
                event_jobs.sync_reward_intake(db, post_503)
            self.assertEqual(seen, ["reward-receipt"])
            self.assertEqual(db.execute("SELECT delivered FROM reward_intake WHERE seq=1").fetchone()[0], 0)

    def test_accepted_delivery_samples_the_same_clock_as_uploads_after_rollback(self):
        import desk_outbox
        from contextlib import closing
        head = "e" * 40
        with closing(sqlite3.connect(":memory:")) as db:
            event_jobs.initialize(db)
            desk_outbox.initialize(db)
            with db:
                db.execute("INSERT INTO intake_clock VALUES (1,6000)")
                db.execute("""INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id)
                              VALUES (?,'L-test',?,6000,1,1)""", (head, "f" * 64))
                with patch("time.time", return_value=2000):
                    self.assertEqual(event_jobs.intake_time(db), 6000)
            record = {"run_id": 601, "run_attempt": 1, "verdict": "ACCEPTED", "head_sha": head}
            desk_outbox.enqueue(db, record)
            with patch("time.time", return_value=2010), patch.object(desk_outbox, "send_verdict") as send:
                desk_outbox.drain(db, "https://desk.example/api/verdict", SECRET)
            self.assertEqual(send.call_args.kwargs["intake_now"], 6010)
            self.assertEqual(json.loads(send.call_args.args[2]), record)
            with db, patch("time.time", return_value=5610):
                self.assertEqual(event_jobs.intake_time(db), 9610)

    def test_publication_waits_for_the_desk_and_checks_before_reading_source(self):
        from contextlib import closing
        with closing(sqlite3.connect(":memory:")) as db:
            event_jobs.initialize(db)
            head = "b"*40
            db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES(?,?,?,?,1,1)",
                       (head, "L-test", "f"*64, 100))
            job = (1, 0, head, json.dumps({"lemma_id":"L-test","run_id":123}), 0)
            with patch.object(merge_proofs, "eligible", return_value=[job]), patch.object(merge_proofs, "preflight") as preflight:
                for result in ({"closes_at": 4000, "wait_seconds": 120, "canonical": True},
                               {"closes_at": 4000, "wait_seconds": 0, "canonical": True,
                                "intake_closes_at": int(time.time()) + 4000}, {}):
                    with patch.object(merge_proofs, "signed_request", return_value=result):
                        merge_proofs.drain(db, None, Path("unused"), 1, desk_url="https://example/api/desk", desk_secret=SECRET)
                    self.assertEqual(db.execute("SELECT state FROM proof_merges WHERE job_id=1").fetchone()[0], "retry")
                with patch.object(merge_proofs, "signed_request", return_value={"closes_at":4000, "wait_seconds":0, "canonical":False}):
                    merge_proofs.drain(db, None, Path("unused"), 1, desk_url="https://example/api/desk", desk_secret=SECRET)
                self.assertEqual(db.execute("SELECT state FROM proof_merges WHERE job_id=1").fetchone()[0], "skipped")
                preflight.assert_not_called()

    def test_streaming_bundle_pack_and_unpack_validates_hashes_and_magic(self):
        lean_bytes = b"import Mathlib\ntheorem Conjectures.Goldbach.Demo : True := trivial\n"
        kproof_bytes = b"KPRF\x01\x00\x01\x02\x03" * 2048
        now = int(time.time())
        ticket_data = {
            "v": 1,
            "problem": "goldbach",
            "gap": "L-goldbach-demo",
            "kind": "prove",
            "module": "Conjectures.Goldbach.Demo",
            "file": "lean/Conjectures/Goldbach/Demo.lean",
            "statement": "True",
            "statement_sha256": hashlib.sha256(b"True").hexdigest(),
            "imports": [],
            "handle": "alice",
            "github_uid": 12345,
            "submission_id": "a" * 40,
            "source_sha256": hashlib.sha256(lean_bytes).hexdigest(),
            "kproof_sha256": hashlib.sha256(kproof_bytes).hexdigest(),
            "throttled": False,
            "expires_at": now + 600,
        }
        signed = make_upload_ticket(SECRET, ticket_data)
        verified = receive_webhook.verify_upload_ticket(SECRET, signed, now)
        self.assertEqual(verified["submission_id"], "a" * 40)

        from deploy.desk import sign_upload_ticket, verify_upload_ticket
        long_ticket = dict(ticket_data, statement="∀ n : ℕ, " * 900 + "True")
        legacy = make_upload_ticket(SECRET, long_ticket)
        self.assertGreater(len(legacy), 4096)
        compact = sign_upload_ticket(SECRET, long_ticket)
        self.assertLess(len(compact), 4096)
        for verify in (verify_upload_ticket, receive_webhook.verify_upload_ticket):
            for ticket in (legacy, compact):
                self.assertEqual(verify(SECRET, ticket, now), long_ticket)
                self.assertIsNone(verify(SECRET, ticket, now + 601))
                self.assertIsNone(verify(b"wrong-key", ticket, now))

        compressed = receive_webhook.pack_submission_bundle(lean_bytes, kproof_bytes)
        with tempfile.TemporaryDirectory() as folder:
            dest = Path(folder)
            receive_webhook.stream_unpack_bundle(
                io.BytesIO(compressed), len(compressed), verified, dest,
            )
            self.assertEqual((dest / "proof.lean").read_bytes(), lean_bytes)
            self.assertEqual((dest / "proof.kproof").read_bytes(), kproof_bytes)

            # Also verify HTTP/1.1 Transfer-Encoding: chunked streaming (used by nginx HTTP/2 -> HTTP/1.1 unbuffered proxy)
            chunked_wire = bytearray()
            for idx in range(0, len(compressed), 37):
                piece = compressed[idx:idx + 37]
                chunked_wire.extend(f"{len(piece):x}\r\n".encode("ascii"))
                chunked_wire.extend(piece)
                chunked_wire.extend(b"\r\n")
            chunked_wire.extend(b"0\r\n\r\n")
            dest_chunked = dest / "chunked"
            dest_chunked.mkdir()
            reader = receive_webhook._ChunkedBodyReader(io.BytesIO(bytes(chunked_wire)), max_bytes=len(compressed) + 16)
            receive_webhook.stream_unpack_bundle(reader, None, verified, dest_chunked)
            self.assertEqual((dest_chunked / "proof.lean").read_bytes(), lean_bytes)
            self.assertEqual((dest_chunked / "proof.kproof").read_bytes(), kproof_bytes)

            with self.assertRaises(receive_webhook.BundleError) as over_ctx:
                small_reader = receive_webhook._ChunkedBodyReader(io.BytesIO(bytes(chunked_wire)), max_bytes=10)
                receive_webhook.stream_unpack_bundle(small_reader, None, verified, dest_chunked)
            self.assertEqual(over_ctx.exception.status, 413)

            bad_ticket = {**verified, "source_sha256": "0" * 64}
            with self.assertRaises(receive_webhook.BundleError) as ctx:
                receive_webhook.stream_unpack_bundle(
                    io.BytesIO(compressed), len(compressed), bad_ticket, dest,
                )
            self.assertEqual(ctx.exception.status, 422)

            bad_kp = b"XXXX\x0112345"
            bad_compressed = receive_webhook.pack_submission_bundle(lean_bytes, bad_kp)
            bad_kp_ticket = {**verified, "kproof_sha256": hashlib.sha256(bad_kp).hexdigest()}
            with self.assertRaises(receive_webhook.BundleError) as ctx2:
                receive_webhook.stream_unpack_bundle(
                    io.BytesIO(bad_compressed), len(bad_compressed), bad_kp_ticket, dest,
                )
            self.assertEqual(ctx2.exception.code, "invalid_kproof_magic")

    def test_fast_track_priority_and_adaptive_slow_cap_in_jenkins_dispatch(self):
        # Slow jobs fill every slot the fast lane is not using, up to the runner's slow limit.
        expected_caps = {0: 9, 1: 9, 2: 9, 3: 9, 4: 9, 5: 8, 6: 7, 7: 6, 8: 5, 9: 4, 10: 3, 11: 2, 12: 1, 13: 0}
        for fast_n, cap in expected_caps.items():
            self.assertEqual(jenkins_dispatch.slow_authoritative_cap(fast_n), cap)
        # Fast jobs keep their reserved slots and only borrow slow slots that are idle.
        for slow_n, cap in {0: 13, 4: 9, 9: 4, 10: 4, 13: 4}.items():
            self.assertEqual(jenkins_dispatch.fast_authoritative_cap(slow_n), cap)
        # Without the backlog override, pull request checks use the ordinary slow cap.
        self.assertEqual(jenkins_dispatch.pr_backlog_cap(2, 0), 9)
        self.assertEqual(jenkins_dispatch.pr_backlog_cap(6, 0), 7)

        # Case 1: 2 fast + 2 private_slow + 6 legacy_pr -> all ten run (2 fast, 8 slow within the slow limit)
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        with db:
            for idx in range(1, 7):
                db.execute(
                    "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, ?, ?, ?)",
                    (idx, f"{idx:040x}", 4000 + idx, str(9000 + idx), f"pr:{idx}"),
                )
            for idx in (7, 8):
                sub = f"{idx:040x}"
                db.execute(
                    "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                    (idx, sub, f"bundle:slow:{sub}", f"upload:{idx}"),
                )
            for idx in (9, 10):
                sub = f"{idx:040x}"
                db.execute(
                    "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                    (idx, sub, f"bundle:fast:{sub}", f"upload:{idx}"),
                )

        enqueued_order = []
        client = MagicMock()
        client.enqueue.side_effect = lambda name, params: (enqueued_order.append(params["CI_JOB_ID"]) or (100 + params["CI_JOB_ID"]))

        jenkins_dispatch.dispatch(db, client, {
            "authoritative": "goldbach-formal-isolated",
            "authoritative-pr": "goldbach-formal-isolated",
        })
        self.assertEqual(enqueued_order, [9, 10, 7, 8, 1, 2, 3, 4, 5, 6])

        # Case 2: Under heavy Fast-Track load (6 fast inflight), the slow pool keeps the 7 free slots
        db2 = sqlite3.connect(":memory:")
        event_jobs.initialize(db2)
        jenkins_dispatch.initialize(db2)
        with db2:
            for idx in range(1, 7):
                sub = f"{idx:040x}"
                db2.execute(
                    "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                    (idx, sub, f"bundle:fast:{sub}", f"upload:{idx}"),
                )
                db2.execute(
                    "INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                    (idx, 200 + idx, 300 + idx),
                )
            for idx in range(11, 15):
                db2.execute(
                    "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, ?, ?, ?)",
                    (idx, f"{idx:040x}", 5000 + idx, str(9000 + idx), f"pr:{idx}"),
                )
        enqueued_heavy = []
        client2 = MagicMock()
        client2.enqueue.side_effect = lambda name, params: (enqueued_heavy.append(params["CI_JOB_ID"]) or (500 + params["CI_JOB_ID"]))
        jenkins_dispatch.dispatch(db2, client2, {
            "authoritative": "goldbach-formal-isolated",
            "authoritative-pr": "goldbach-formal-isolated",
        })
        self.assertEqual(enqueued_heavy, [11, 12, 13, 14])

    def test_pull_request_backlog_slots_only_widen_pull_request_checks(self):
        import importlib
        previous = os.environ.get("GOLDBACH_PR_BACKLOG_SLOTS")
        os.environ["GOLDBACH_PR_BACKLOG_SLOTS"] = "2"
        try:
            widened = importlib.reload(jenkins_dispatch)
            # Private bundles stay at the ordinary slow cap; pull requests get the two extra slots.
            self.assertEqual(widened.slow_authoritative_cap(0), 9)
            self.assertEqual(widened.pr_backlog_cap(0, 0), 11)
            self.assertEqual(widened.pr_backlog_cap(6, 0), 9)
        finally:
            if previous is None:
                os.environ.pop("GOLDBACH_PR_BACKLOG_SLOTS", None)
            else:
                os.environ["GOLDBACH_PR_BACKLOG_SLOTS"] = previous
            importlib.reload(jenkins_dispatch)

    def test_unconfirmed_dispatch_expires_and_releases_its_slot(self):
        db = sqlite3.connect(":memory:")
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        with db:
            for idx, head in ((1, "a" * 40), (2, "b" * 40)):
                db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                           (idx, head, f"bundle:slow:{head}", f"upload:{idx}"))
                db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', NULL, NULL, NULL)",
                           (idx,))
        with db:
            db.execute("INSERT INTO jenkins_dispatch_times VALUES (1, ?)",
                       (int(time.time()) - jenkins_dispatch.UNCONFIRMED_TTL - 60,))
        client = MagicMock()
        client.get.return_value = {"items": [], "builds": []}
        jenkins_dispatch.reconcile(db, client)
        results = dict(db.execute("SELECT job_id, result FROM jenkins_dispatches"))
        # The stale enqueue is abandoned so it stops holding a slot; the fresh one is still pending.
        self.assertEqual(results[1], "ABORTED")
        self.assertIsNone(results[2])
        # A legacy row without a recorded time starts its window instead of expiring at once.
        started = db.execute("SELECT dispatched_at FROM jenkins_dispatch_times WHERE job_id=2").fetchone()
        self.assertIsNotNone(started)
        db.close()

    def test_two_stage_formal_judge_kproof_short_circuit_and_moderation(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)

            def setup_bundle(job_id, sub_id, *, with_kproof=True):
                bdir = submissions / sub_id
                bdir.mkdir(parents=True, exist_ok=True)
                lean_src = b"import Mathlib\ntheorem Conjectures.Goldbach.Demo : True := trivial\n"
                (bdir / "proof.lean").write_bytes(lean_src)
                kp_sha = None
                if with_kproof:
                    kp = b"KPRF\x01demo"
                    (bdir / "proof.kproof").write_bytes(kp)
                    kp_sha = hashlib.sha256(kp).hexdigest()
                ticket = {
                    "v": 1,
                    "problem": "goldbach",
                    "gap": "L-goldbach-demo",
                    "kind": "prove",
                    "module": "Conjectures.Goldbach.Demo",
                    "file": "lean/Conjectures/Goldbach/Demo.lean",
                    "statement": "True",
                    "statement_sha256": hashlib.sha256(b"True").hexdigest(),
                    "imports": [],
                    "handle": "alice",
                    "github_uid": 555,
                    "submission_id": sub_id,
                    "source_sha256": hashlib.sha256(lean_src).hexdigest(),
                    "kproof_sha256": kp_sha,
                    "throttled": False,
                    "expires_at": int(time.time()) + 600,
                }
                (bdir / "ticket.json").write_text(json.dumps(ticket), encoding="utf-8")
                with db:
                    db.execute(
                        "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                        (job_id, sub_id, f"bundle:fast:{sub_id}", f"upload:{sub_id}"),
                    )
                return bdir

            def fake_prepare(bundle_dir, base, work):
                (work / "gap.id").write_text("L-goldbach-demo\n")
                (work / "statement.txt").write_text("True")
                (work / "task.kind").write_text("prove")
                (work / "pr.module").write_text("Conjectures.Goldbach.Demo\n")
                (work / "proof.lean").write_bytes((bundle_dir / "proof.lean").read_bytes())
                if (bundle_dir / "proof.kproof").is_file():
                    (work / "proof.kproof").write_bytes((bundle_dir / "proof.kproof").read_bytes())
                return "lean/Conjectures/Goldbach/Demo.lean"

            # Case 1: Stage-1 KProof tamper (sorryAx) -> instant permanent ban, 0 Stage-2 verify() calls!
            sub1 = "1" * 40
            setup_bundle(1, sub1)
            kp_worker = MagicMock()
            kp_worker.verify_kproof.side_effect = ProofRejected("REJECTED (sorry): theorem uses sorryAx")
            work1 = root / "w1"
            work1.mkdir()
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_moderation") as rep_mod, \
                 patch("formal_proof.verify") as stage2_verify:
                run1 = judge(
                    db, None, 1, work1, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker,
                    slow_slots=BoundedSemaphore(2),
                )
            stage2_verify.assert_not_called()
            rep_mod.assert_called_once()
            self.assertEqual(rep_mod.call_args.kwargs["kind"], "tamper")
            payload1 = json.loads(db.execute("SELECT payload FROM desk_outbox WHERE run=?", (run1,)).fetchone()[0])
            self.assertEqual(payload1["verdict"], "REJECTED")

            # Case 1b: Stage-1 KProof redeclares -> ordinary rejection diagnostic, NO permanent ban!
            sub1b = "b" * 40
            setup_bundle(11, sub1b)
            kp_worker1b = MagicMock()
            kp_worker1b.verify_kproof.side_effect = ProofRejected(
                "REJECTED (redeclares): Conjectures.Goldbach.Demo redeclares Foo.congr_simp already provided by another module"
            )
            work1b = root / "w1b"
            work1b.mkdir()
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_moderation") as rep_mod1b, \
                 patch("formal_proof.report_diagnostic") as rep_diag1b, \
                 patch("formal_proof.verify") as stage2_verify1b:
                run1b = judge(
                    db, None, 11, work1b, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker1b,
                    slow_slots=BoundedSemaphore(2),
                )
            stage2_verify1b.assert_not_called()
            rep_mod1b.assert_not_called()
            rep_diag1b.assert_called_once()
            payload1b = json.loads(db.execute("SELECT payload FROM desk_outbox WHERE run=?", (run1b,)).fetchone()[0])
            self.assertEqual(payload1b["verdict"], "REJECTED")

            # Case 2: Stage-1 KProof passes -> Stage-2 hits 124 timeout -> stage2_resource_limit strike!
            sub2 = "2" * 40
            bdir2 = setup_bundle(2, sub2)
            kp_worker2 = MagicMock()
            kp_worker2.verify_kproof.return_value = {"rests_on": [], "defs": []}
            work2 = root / "w2"
            work2.mkdir()
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_kernel_verified", return_value={"throttled": False}) as rep_kv, \
                 patch("formal_proof.report_moderation", return_value={"strikes": 1, "action": "warn"}) as rep_mod2, \
                 patch("formal_proof.report_diagnostic"), \
                 patch("formal_proof.verify", side_effect=ProofRejected("REJECTED (timeout): Lean compilation exceeded the 30-minute time limit")):
                judge(
                    db, None, 2, work2, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker2,
                    slow_slots=BoundedSemaphore(2),
                )
            rep_kv.assert_called_once()
            rep_mod2.assert_called_once()
            self.assertEqual(rep_mod2.call_args.kwargs["kind"], "stage2_resource_limit")
            self.assertFalse(bdir2.exists())

            # Case 3: Stage-1 passes + Stage-2 ACCEPTED -> kproof deleted, proof.lean preserved for merge_proofs!
            sub3 = "3" * 40
            bdir3 = setup_bundle(3, sub3)
            work3 = root / "w3"
            work3.mkdir()
            accepted_manifest = {
                "rests_on": [{"module": "Conjectures.Goldbach.Demo", "sha256": "f" * 64}],
                "defs": [],
            }
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_kernel_verified", return_value={"throttled": False}), \
                 patch("formal_proof.report_diagnostic"), \
                 patch("formal_proof.verify", return_value=accepted_manifest):
                judge(
                    db, None, 3, work3, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker2,
                    slow_slots=BoundedSemaphore(2),
                )
            self.assertFalse((bdir3 / "proof.kproof").exists())
            self.assertTrue((bdir3 / "proof.lean").is_file())

            # Case 4: Throttled actor uses dedicated throttled_slots instead of borrowed slow_slots!
            sub4 = "4" * 40
            bdir4 = setup_bundle(4, sub4)
            work4 = root / "w4"
            work4.mkdir()
            entered = []

            class TrackedSlot:
                def __init__(self, label):
                    self.label = label
                def __enter__(self):
                    entered.append(self.label)
                def __exit__(self, *exc):
                    return False

            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_kernel_verified", return_value={"throttled": True}), \
                 patch("formal_proof.report_diagnostic"), \
                 patch("formal_proof.verify", return_value=accepted_manifest):
                judge(
                    db, None, 4, work4, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker2,
                    slow_slots=TrackedSlot("slow"),
                    throttled_slots=TrackedSlot("throttled"),
                )
            self.assertEqual(entered, ["throttled"])

            # Case 5: Stage-2 fsize / compiler-abort after Stage-1 pass triggers resource strike, never tamper!
            for idx, (job_id, reason) in enumerate((
                (5, "REJECTED (fsize): Lean compilation exceeded the 512 MiB output file limit"),
                (6, "REJECTED (compiler-abort): Lean exited with status 2: internal error"),
            ), start=5):
                sub_id = str(idx) * 40
                setup_bundle(job_id, sub_id)
                wdir = root / f"w{job_id}"
                wdir.mkdir()
                with patch("formal_proof.precheck"), \
                     patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                     patch("formal_proof.authorize"), \
                     patch("formal_proof.report_kernel_verified", return_value={"throttled": False}), \
                     patch("formal_proof.report_moderation", return_value={"strikes": 1, "action": "warn"}) as rep_mod_res, \
                     patch("formal_proof.report_diagnostic"), \
                     patch("formal_proof.verify", side_effect=ProofRejected(reason)):
                    judge(
                        db, None, job_id, wdir, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=submissions, kproof_worker=kp_worker2,
                        slow_slots=BoundedSemaphore(2),
                    )
                rep_mod_res.assert_called_once()
                self.assertEqual(rep_mod_res.call_args.kwargs["kind"], "stage2_resource_limit")

            # Case 6: GRH slow bundle enters both slow_slots and grh_slots, and invokes on_bundle.
            sub7 = "7" * 40
            setup_bundle(7, sub7, with_kproof=False)
            work7 = root / "w7"
            work7.mkdir()
            entered_grh = []
            seen_bundles = []

            class TrackedSlot2:
                def __init__(self, label):
                    self.label = label
                def __enter__(self):
                    entered_grh.append(self.label)
                def __exit__(self, *exc):
                    return False

            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_diagnostic"), \
                 patch("formal_proof.grh_reached", return_value=True), \
                 patch("formal_proof.verify", return_value=accepted_manifest):
                judge(
                    db, None, 7, work7, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker2,
                    slow_slots=TrackedSlot2("slow"),
                    grh_slots=TrackedSlot2("grh"),
                    on_bundle=lambda h, g, s: seen_bundles.append((h, g, s)),
                )
            self.assertEqual(entered_grh, ["grh", "slow"])
            self.assertEqual(seen_bundles, [("alice", "L-goldbach-demo", sub7)])

            # Case 7: Stage-1 KProof varint/count decoder limit -> falls back to slow-lane Stage-2 without ban!
            sub8 = "8" * 40
            setup_bundle(8, sub8)
            work8 = root / "w8"
            work8.mkdir()
            kp_worker_limit = MagicMock()
            kp_worker_limit.verify_kproof.side_effect = ProofRejected(
                "REJECTED (kproof): malformed kproof artifact: varint exceeds byte limit in kproof"
            )
            entered_fallback = []

            class TrackedSlot3:
                def __init__(self, label):
                    self.label = label
                def __enter__(self):
                    entered_fallback.append(self.label)
                def __exit__(self, *exc):
                    return False

            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_kernel_verified") as rep_kv8, \
                 patch("formal_proof.report_moderation") as rep_mod8, \
                 patch("formal_proof.report_diagnostic"), \
                 patch("formal_proof.verify", return_value=accepted_manifest) as stage2_verify8:
                run8 = judge(
                    db, None, 8, work8, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker_limit,
                    slow_slots=TrackedSlot3("slow"),
                )
            rep_kv8.assert_not_called()
            rep_mod8.assert_not_called()
            stage2_verify8.assert_called_once()
            self.assertEqual(entered_fallback, ["slow"])
            payload8 = json.loads(db.execute("SELECT payload FROM desk_outbox WHERE run=?", (run8,)).fetchone()[0])
            self.assertEqual(payload8["verdict"], "ACCEPTED")

            # Case 8: Other malformed kproof artifact -> ordinary rejection diagnostic, NO permanent ban!
            sub9 = "9" * 40
            setup_bundle(9, sub9)
            work9 = root / "w9"
            work9.mkdir()
            kp_worker_malformed = MagicMock()
            kp_worker_malformed.verify_kproof.side_effect = ProofRejected(
                "REJECTED (kproof): malformed kproof artifact: unexpected end of kproof stream"
            )
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_moderation") as rep_mod9, \
                 patch("formal_proof.report_diagnostic") as rep_diag9, \
                 patch("formal_proof.verify") as stage2_verify9:
                run9 = judge(
                    db, None, 9, work9, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker_malformed,
                    slow_slots=BoundedSemaphore(2),
                )
            stage2_verify9.assert_not_called()
            rep_mod9.assert_not_called()
            rep_diag9.assert_called_once()
            payload9 = json.loads(db.execute("SELECT payload FROM desk_outbox WHERE run=?", (run9,)).fetchone()[0])
            self.assertEqual(payload9["verdict"], "REJECTED")

            # Case 9: Module-mismatch kproof -> STILL triggers tamper moderation ban!
            sub10 = "c" * 40
            setup_bundle(12, sub10)
            work10 = root / "w10"
            work10.mkdir()
            kp_worker_mismatch = MagicMock()
            kp_worker_mismatch.verify_kproof.side_effect = ProofRejected(
                "REJECTED (kproof): kproof declares module Conjectures.Goldbach.Other, expected Conjectures.Goldbach.Demo"
            )
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_moderation") as rep_mod10, \
                 patch("formal_proof.verify") as stage2_verify10:
                judge(
                    db, None, 12, work10, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=submissions, kproof_worker=kp_worker_mismatch,
                    slow_slots=BoundedSemaphore(2),
                )
            stage2_verify10.assert_not_called()
            rep_mod10.assert_called_once()
            self.assertEqual(rep_mod10.call_args.kwargs["kind"], "tamper")

            # Case 10: Unexpected Stage-2 infrastructure failure reports a sanitized diagnostic
            # instead of leaving diagnostic=None on state:error.
            sub11 = "d" * 40
            setup_bundle(13, sub11, with_kproof=False)
            work11 = root / "w11"
            work11.mkdir()
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_moderation") as rep_mod11, \
                 patch("formal_proof.report_diagnostic") as rep_diag11, \
                 patch("formal_proof.verify", side_effect=subprocess.CalledProcessError(143, ["docker"])):
                with self.assertRaises(subprocess.CalledProcessError):
                    judge(
                        db, None, 13, work11, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=submissions,
                        slow_slots=BoundedSemaphore(2),
                    )
            rep_mod11.assert_not_called()
            rep_diag11.assert_called_once()
            self.assertIn("INFRASTRUCTURE ERROR:", rep_diag11.call_args.kwargs["diagnostic"])

    def test_merge_private_commits_directly_to_main_reports_published_and_cleans_bundle(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            store = root / "store"
            base = store / "init-base"
            (base / "lean").mkdir(parents=True)
            (base / "research").mkdir(parents=True)
            store.mkdir(exist_ok=True)
            (store / "current").symlink_to(base)

            for name in merge_proofs.TRUST_FILES:
                data = f"pinned-{name}\n".encode()
                (base / "lean" / name).write_bytes(data)

            (base / "research/gaps.json").write_text(json.dumps({"gaps": [{
                "id": "L-goldbach-demo",
                "module": "Conjectures.Goldbach.Demo",
                "file": "lean/Conjectures/Goldbach/Demo.lean",
                "statement": "True",
            }]}))
            (base / "research/problems.json").write_text("{}")

            sub_id = "d" * 40
            submissions = root / "submissions"
            bdir = submissions / sub_id
            bdir.mkdir(parents=True)
            proof_content = b"import Mathlib\ntheorem Conjectures.Goldbach.Demo : True := trivial\n"
            proof_sha256 = hashlib.sha256(proof_content).hexdigest()
            (bdir / "proof.lean").write_bytes(proof_content)
            (bdir / "ticket.json").write_text(json.dumps({
                "handle": "alice", "github_uid": 88888, "submission_id": sub_id,
            }))

            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            jenkins_dispatch.initialize(db)
            db.execute("CREATE TABLE desk_outbox (run INTEGER, attempt INTEGER, payload TEXT, delivered INTEGER)")
            record = {
                "lemma_id": "L-goldbach-demo",
                "kind": "prove",
                "module": "Conjectures.Goldbach.Demo",
                "head_sha": sub_id,
                "verdict": "ACCEPTED",
                "run_id": 9001,
                "run_attempt": 1,
                "manifest": {
                    "rests_on": [{"module": "Conjectures.Goldbach.Demo", "sha256": proof_sha256}],
                    "defs": [],
                },
            }
            with db:
                db.execute("INSERT INTO ci_jobs VALUES (10, 'authoritative', ?, 0, ?, 'upload')", (sub_id, f"bundle:fast:{sub_id}"))
                db.execute("INSERT INTO desk_runs VALUES (10, 9001)")
                db.execute("INSERT INTO desk_outbox VALUES (9001, 1, ?, 1)", (json.dumps(record),))
                db.execute("INSERT INTO jenkins_dispatches VALUES (10, 'goldbach-formal-isolated', 1, 1, 'SUCCESS')")

            remote = root / "remote.git"
            subprocess.run(["git", "init", "-q", "--bare", "-b", "main", remote], check=True)

            def git(*args):
                return subprocess.check_output(["git", "--git-dir", remote, "--work-tree", base,
                                                "-c", "user.name=Fixture", "-c", "user.email=test@example.org", *args])

            git("add", "lean", "research")
            git("commit", "-qm", "baseline")
            path = "lean/Conjectures/Goldbach/Demo.lean"
            checks = {}

            def fake_api(method, uri, body=None):
                if method == "GET" and "/check-runs?" in uri:
                    return {"check_runs": list(checks.values())}
                if method == "POST" and uri.endswith("/check-runs"):
                    checks[body["external_id"]] = {**body, "id": 777001, "app": {"id": merge_proofs.APP_ID}}
                    return {"id": 777001}
                if method == "GET" and uri.endswith("/git/ref/heads/main"):
                    return {"object": {"sha": git("rev-parse", "main").decode().strip()}}
                if method == "GET" and "/commits?sha=" in uri:
                    return [{"sha": git("log", "-1", "--format=%H", "main", "--", path).decode().strip()}]
                if method == "GET" and "/contents/" in uri:
                    return {"type": "file", "path": path, "sha": git("rev-parse", "main:" + path).decode().strip()}
                raise AssertionError(f"Unexpected GitHub API call: {method} {uri}")

            app = MagicMock()
            app.request.side_effect = fake_api
            app.permissions = {"checks": "write"}
            with patch.object(merge_proofs.ProofGit, "url", remote.as_uri()), patch(
                    "merge_proofs.report_published", side_effect=[TimeoutError("Desk unavailable"), None]) as receipts:
                def publish():
                    merge_proofs.drain(db, app, store, 1, submissions_dir=submissions,
                                       desk_url="https://desk.example", desk_secret=SECRET)
                with patch("merge_proofs.os.replace", side_effect=OSError("switch interrupted")):
                    publish()
                self.assertEqual((store / "current").resolve(), base)
                self.assertFalse(any(store.glob("*-stage-*")))
                self.assertEqual(checks, {})
                receipts.assert_not_called()
                self.assertTrue(bdir.is_dir())
                self.assertEqual(db.execute("SELECT state FROM proof_merges").fetchone(), ("retry",))
                self.assertEqual(db.execute("SELECT count(*) FROM proof_sibling_queue").fetchone(), (0,))
                committed_sha = git("rev-parse", "main").decode().strip()
                db.execute("UPDATE proof_merges SET retry_at=0")
                publish()  # Switch succeeds, but the first Desk receipt times out.
                active = (store / "current").resolve()
                self.assertEqual((active / path).read_bytes(), proof_content)
                self.assertEqual(db.execute("SELECT state FROM proof_merges").fetchone(), ("retry",))
                self.assertTrue(bdir.is_dir())
                db.execute("UPDATE proof_merges SET retry_at=0")
                publish()
                self.assertEqual((store / "current").resolve(), active)
            self.assertEqual(git("rev-parse", "main").decode().strip(), committed_sha)
            self.assertEqual(git("rev-list", "--count", "main").strip(), b"2")
            self.assertEqual(git("show", "main:" + path), proof_content)
            self.assertEqual(git("log", "-1", "--format=%an <%ae>", "main").decode().strip(),
                             "alice <88888+alice@users.noreply.github.com>")
            self.assertEqual(len(checks), 1)
            self.assertEqual(receipts.call_count, 2)
            receipts.assert_called_with(
                "https://desk.example",
                SECRET,
                run_id=9001,
                gap="L-goldbach-demo",
                commit_sha=committed_sha,
                check_id=777001,
            )
            self.assertFalse(bdir.exists())  # private bundle cleaned up after main commit!
            published_base = (store / "current").resolve()
            self.assertEqual(
                (published_base / "lean/Conjectures/Goldbach/Demo.lean").read_bytes(),
                proof_content,
            )

    def test_prepare_dep_kproofs_handles_cross_device_stage_dir(self):
        import errno
        import os
        import stat
        import verify_proof

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            work = root / "work"
            project = root / "project"
            toolchain = root / "toolchain"
            req_dir = root / "stage" / "req-1"
            work.mkdir()
            req_dir.mkdir(parents=True)
            mod = "Conjectures.Cuts.Task000000000000000000000001"
            src = project / "Conjectures/Cuts/Task000000000000000000000001.lean"
            src.parent.mkdir(parents=True)
            src.write_bytes(b"import Mathlib\ntheorem t : True := trivial\n")
            worker = verify_proof.KProofWorker(root / "stage")

            def fake_run(cmd, **kwargs):
                out_dir = work / "kproof-deps-out"
                if "-o" in cmd:
                    art = Path(cmd[cmd.index("-o") + 1]).name
                    (out_dir / art).write_bytes(b"OLEAN")
                elif "--export-kproof" in cmd:
                    kp = Path(cmd[cmd.index("--export-kproof") + 2]).name
                    (out_dir / kp).write_bytes(b"KPRF\x01dep")
                return MagicMock(returncode=0)

            real_rename = os.rename

            def cross_device_rename(src_path, dst_path):
                if str(dst_path).endswith("dep_0.kproof"):
                    raise OSError(errno.EXDEV, "Invalid cross-device link", str(src_path), str(dst_path))
                return real_rename(src_path, dst_path)

            with patch.dict(os.environ, {}, clear=False), \
                 patch.object(verify_proof.os, "chown"), \
                 patch.object(verify_proof.subprocess, "check_output", return_value=str(project)), \
                 patch.object(verify_proof.subprocess, "run", side_effect=fake_run), \
                 patch("shutil.os.rename", side_effect=cross_device_rename):
                os.environ.pop("GOLDBACH_LEAN_DEP_CACHE", None)
                staged = worker.prepare_dependencies([mod], work, project, toolchain, root / "own.sh", req_dir)

            self.assertEqual(staged, ["/stage/req-1/dep_0.kproof"])
            kp_file = req_dir / "dep_0.kproof"
            self.assertEqual(kp_file.read_bytes(), b"KPRF\x01dep")
            self.assertEqual(stat.S_IMODE(kp_file.stat().st_mode), 0o644)
            self.assertFalse((work / "kproof-deps-out" / "dep_0.kproof").exists())

    def test_waiting_on_grh_or_slow_slot_wakes_immediately_on_supersede_and_releases_slots(self):
        from threading import BoundedSemaphore, Event
        import formal_proof
        from site_runner import ActiveProofRegistry
        from verify_proof import ProofCancelled

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            submissions = root / "submissions"
            db = sqlite3.connect(":memory:", check_same_thread=False)
            event_jobs.initialize(db)
            lean_bytes = b"import Mathlib\ntheorem Conjectures.Goldbach.Demo : True := trivial\n"
            stmt_bytes = b"theorem Conjectures.Goldbach.Demo : True := trivial\n"
            stmt_hash = hashlib.sha256(stmt_bytes).hexdigest()

            def add_bundle(job_id, sub):
                bdir = submissions / sub
                bdir.mkdir(parents=True, exist_ok=True)
                (bdir / "proof.lean").write_bytes(lean_bytes)
                (bdir / "ticket.json").write_text(json.dumps({
                    "v": 1, "submission_id": sub, "handle": "alice", "gap": "L-grh-wait",
                    "kind": "prove", "module": "Conjectures.Goldbach.Demo",
                    "statement_sha256": stmt_hash, "shared_rewards": False,
                }), encoding="utf-8")
                with db:
                    db.execute(
                        "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                        (job_id, sub, f"bundle:slow:{sub}", f"upload:{sub}"),
                    )

            def fake_prepare(bdir, base, work):
                (work / "gap.id").write_text("L-grh-wait\n")
                (work / "statement.txt").write_bytes(stmt_bytes)
                (work / "task.kind").write_text("prove\n")
                (work / "pr.module").write_text("Conjectures.Goldbach.Demo\n")
                return "Conjectures/Goldbach/Demo.lean"

            # 1) Bundle waiting on occupied GRH_FORMAL_SLOTS does NOT hold slow_slots and wakes up promptly on supersede.
            sub_old, sub_new = "1" * 40, "2" * 40
            add_bundle(10, sub_old)
            grh_slots = BoundedSemaphore(1)
            slow_slots = BoundedSemaphore(1)
            grh_slots.acquire()  # All GRH slots busy
            registry = ActiveProofRegistry()
            entered_wait = Event()
            outcome = []
            real_register = registry.register_bundle

            def tracked_register(*args, **kwargs):
                real_register(*args, **kwargs)
                entered_wait.set()

            work1 = root / "w1"
            work1.mkdir()

            def run_old():
                try:
                    with registry.track(0, sub_old, job_id=10) as (on_container, cancelled):
                        judge(
                            db, None, 10, work1, root, root, root,
                            desk_url="https://desk.example", secret=SECRET,
                            submissions_dir=submissions,
                            slow_slots=slow_slots, grh_slots=grh_slots,
                            on_container=on_container, cancelled=cancelled,
                            on_bundle=tracked_register,
                        )
                    outcome.append("completed")
                except ProofCancelled:
                    outcome.append("cancelled")

            with patch.object(formal_proof, "SLOT_WAIT_POLL_SECONDS", 0.05), \
                 patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.grh_reached", return_value=True), \
                 patch("formal_proof.verify") as verify_mock:
                worker = Thread(target=run_old, daemon=True)
                worker.start()
                self.assertTrue(entered_wait.wait(timeout=5))
                time.sleep(0.1)
                # Waiting on GRH slots must not hog slow_slots!
                self.assertTrue(slow_slots.acquire(blocking=False))
                slow_slots.release()
                # Newer submission supersedes job 10 -> wakes up promptly without touching grh_slots.
                with registry.track(0, sub_new, job_id=11):
                    registry.register_bundle(
                        "alice", "L-grh-wait", sub_new,
                        kind="prove", module="Conjectures.Goldbach.Demo",
                        statement_sha256=stmt_hash, shared=False, job_id=11,
                    )
                worker.join(timeout=2)
                self.assertFalse(worker.is_alive())
            self.assertEqual(outcome, ["cancelled"])
            verify_mock.assert_not_called()
            grh_slots.release()

            # 2) Bundle that already acquired grh_slots and is waiting on slow_slots releases grh_slots on cancel.
            sub_old2 = "3" * 40
            add_bundle(12, sub_old2)
            slow_slots2 = BoundedSemaphore(1)
            slow_slots2.acquire()  # All slow slots busy; GRH slot free
            grh_acquired = Event()
            outcome2 = []
            work2 = root / "w2"
            work2.mkdir()

            class SignallingSemaphore(BoundedSemaphore):
                def __init__(self, value=1):
                    super().__init__(value)
                def acquire(self, blocking=True, timeout=None):
                    ok = super().acquire(blocking=blocking, timeout=timeout)
                    if ok:
                        grh_acquired.set()
                    return ok

            grh_slots2 = SignallingSemaphore(1)
            cancel2 = Event()

            def run_old2():
                try:
                    judge(
                        db, None, 12, work2, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=submissions,
                        slow_slots=slow_slots2, grh_slots=grh_slots2,
                        cancelled=cancel2,
                    )
                    outcome2.append("completed")
                except ProofCancelled:
                    outcome2.append("cancelled")

            with patch.object(formal_proof, "SLOT_WAIT_POLL_SECONDS", 0.05), \
                 patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.grh_reached", return_value=True), \
                 patch("formal_proof.verify") as verify_mock2:
                worker2 = Thread(target=run_old2, daemon=True)
                worker2.start()
                self.assertTrue(grh_acquired.wait(timeout=5))
                time.sleep(0.08)
                cancel2.set()
                worker2.join(timeout=2)
                self.assertFalse(worker2.is_alive())
            self.assertEqual(outcome2, ["cancelled"])
            verify_mock2.assert_not_called()
            # Outer grh_slots2 MUST have been released cleanly when inner slow_slots2 wait was cancelled.
            self.assertTrue(grh_slots2.acquire(blocking=False))
            grh_slots2.release()
            slow_slots2.release()

            # 3) PR check blocked on grh_slots also wakes up promptly when superseded by a newer PR head.
            pr_head_old, pr_head_new = "4" * 40, "5" * 40
            with db:
                db.execute("INSERT INTO ci_jobs VALUES (20, 'authoritative', ?, 501, '901', 'd-pr')", (pr_head_old,))
            grh_slots3 = BoundedSemaphore(1)
            grh_slots3.acquire()
            pr_ready = Event()
            pr_outcome = []
            work3 = root / "w3"
            work3.mkdir()

            def fake_pr_prepare(app, pr, head, base, work):
                (work / "gap.id").write_text("L-grh-wait\n")
                (work / "statement.txt").write_bytes(stmt_bytes)
                (work / "task.kind").write_text("prove\n")
                (work / "pr.module").write_text("Conjectures.Goldbach.Demo\n")
                (work / "pr.json").write_text(json.dumps({
                    "base": {"sha": "b" * 40, "ref": "main", "repo": {"full_name": "CGandGameEngineLearner/goldbach-proofs"}},
                }), encoding="utf-8")
                pr_ready.set()
                return "Conjectures/Goldbach/Demo.lean"

            fake_app = MagicMock()
            fake_app.request.return_value = {
                "issue_url": "https://api.github.com/repos/CGandGameEngineLearner/goldbach-proofs/issues/501",
                "user": {"type": "User", "login": "alice"},
                "body": "/goldbach-check L-grh-wait",
            }
            fake_pull = {
                "state": "open",
                "head": {"sha": pr_head_old},
                "user": {"login": "alice"},
                "base": {"sha": "b" * 40, "ref": "main", "repo": {"full_name": "CGandGameEngineLearner/goldbach-proofs"}},
            }
            pr_reg = ActiveProofRegistry()

            def run_pr():
                try:
                    with pr_reg.track(501, pr_head_old, job_id=20) as (on_container, cancelled):
                        judge(
                            db, fake_app, 20, work3, root, root, root,
                            desk_url="https://desk.example", secret=SECRET,
                            slow_slots=BoundedSemaphore(1), grh_slots=grh_slots3,
                            on_container=on_container, cancelled=cancelled,
                        )
                    pr_outcome.append("completed")
                except ProofCancelled:
                    pr_outcome.append("cancelled")

            with patch.object(formal_proof, "SLOT_WAIT_POLL_SECONDS", 0.05), \
                 patch("formal_proof.pull_request", return_value=fake_pull), \
                 patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare", side_effect=fake_pr_prepare), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.grh_reached", return_value=True), \
                 patch("formal_proof.verify") as verify_mock3:
                worker3 = Thread(target=run_pr, daemon=True)
                worker3.start()
                self.assertTrue(pr_ready.wait(timeout=5))
                time.sleep(0.08)
                pr_reg.supersede(501, pr_head_new)
                worker3.join(timeout=2)
                self.assertFalse(worker3.is_alive())
            self.assertEqual(pr_outcome, ["cancelled"])
            verify_mock3.assert_not_called()
            grh_slots3.release()
            db.close()

    def test_bundle_supersede_respects_target_identity_shared_rewards_authorization_and_job_id_order(self):
        from desk_verdict import DeskRefused
        import subprocess
        from site_runner import ActiveProofRegistry
        from verify_proof import ProofCancelled

        # 1) Target scoping (kind, module, statement_sha256), shared_rewards isolation, and job_id monotonicity.
        registry = ActiveProofRegistry()
        stmt_a, stmt_b = "a" * 64, "b" * 64
        with patch("site_runner.subprocess.run", return_value=subprocess.CompletedProcess([], 0)) as docker_rm:
            with registry.track(0, "1" * 40, job_id=10) as (on_p1, c_p1), \
                 registry.track(0, "2" * 40, job_id=11) as (on_refute, c_refute), \
                 registry.track(0, "3" * 40, job_id=12) as (on_mod2, c_mod2), \
                 registry.track(0, "4" * 40, job_id=13) as (on_stmt2, c_stmt2), \
                 registry.track(0, "5" * 40, job_id=14) as (on_shared, c_shared):
                on_p1("c-p1", True)
                on_refute("c-refute", True)
                on_mod2("c-mod2", True)
                on_stmt2("c-stmt2", True)
                on_shared("c-shared", True)
                registry.register_bundle("alice", "L-g", "1" * 40, kind="prove", module="Mod.A", statement_sha256=stmt_a, job_id=10)
                # Different kind, module, statement, or shared=True must NOT cancel job 10.
                registry.register_bundle("alice", "L-g", "2" * 40, kind="refute", module="Mod.A", statement_sha256=stmt_a, job_id=11)
                registry.register_bundle("alice", "L-g", "3" * 40, kind="prove", module="Mod.B", statement_sha256=stmt_a, job_id=12)
                registry.register_bundle("alice", "L-g", "4" * 40, kind="prove", module="Mod.A", statement_sha256=stmt_b, job_id=13)
                registry.register_bundle("alice", "L-g", "5" * 40, kind="prove", module="Mod.A", statement_sha256=stmt_a, shared=True, job_id=14)
                self.assertFalse(any(ev.is_set() for ev in (c_p1, c_refute, c_mod2, c_stmt2, c_shared)))

                # Newer matching target (job 20) cancels ONLY job 10.
                with registry.track(0, "6" * 40, job_id=20) as (_on_p2, c_p2):
                    registry.register_bundle("alice", "L-g", "6" * 40, kind="prove", module="Mod.A", statement_sha256=stmt_a, job_id=20)
                    self.assertTrue(c_p1.is_set())
                    self.assertFalse(any(ev.is_set() for ev in (c_refute, c_mod2, c_stmt2, c_shared, c_p2)))

                    # Late-registering OLDER job (job 15 < 20) must cancel ITSELF and never cancel newer job 20.
                    with registry.track(0, "7" * 40, job_id=15) as (on_late_old, c_late_old):
                        on_late_old("c-late-old", True)
                        registry.register_bundle("alice", "L-g", "7" * 40, kind="prove", module="Mod.A", statement_sha256=stmt_a, job_id=15)
                        self.assertTrue(c_late_old.is_set())
                        self.assertFalse(c_p2.is_set())
        self.assertEqual(
            [call.args[0][-1] for call in docker_rm.call_args_list],
            ["c-p1", "c-late-old"],
        )

        # 2) Unauthorized submission (DeskRefused) never calls on_bundle; late older job aborts before verify.
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subs = root / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            stmt_bytes = b"theorem t : True := trivial\n"
            stmt_h = hashlib.sha256(stmt_bytes).hexdigest()

            def mk_bundle(jid, sub, *, shared_in_db=False):
                bdir = subs / sub
                bdir.mkdir(parents=True, exist_ok=True)
                (bdir / "proof.lean").write_bytes(stmt_bytes)
                (bdir / "ticket.json").write_text(json.dumps({
                    "v": 1, "submission_id": sub, "handle": "alice", "gap": "L-auth",
                    "kind": "prove", "module": "Mod.A", "statement_sha256": stmt_h, "shared_rewards": False,
                }), encoding="utf-8")
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)", (jid, sub, f"bundle:slow:{sub}", f"u:{jid}"))
                    if shared_in_db:
                        db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,?)",
                                   (sub, "L-auth", "f" * 64, 100 + jid, jid))

            def fake_prep(bdir, base, work):
                (work / "gap.id").write_text("L-auth\n")
                (work / "statement.txt").write_bytes(stmt_bytes)
                (work / "task.kind").write_text("prove\n")
                (work / "pr.module").write_text("Mod.A\n")
                return "Mod/A.lean"

            mk_bundle(30, "a" * 40)
            work_refused = root / "w_ref"
            work_refused.mkdir()
            on_bundle_mock = MagicMock()
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                 patch("formal_proof.authorize", side_effect=DeskRefused("submission_unavailable")), \
                 patch("formal_proof.report_diagnostic"):
                with self.assertRaises(ProofRefused):
                    judge(
                        db, None, 30, work_refused, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=subs, on_bundle=on_bundle_mock,
                    )
            on_bundle_mock.assert_not_called()

            # reward_intake.shared=1 passes shared=True to register_bundle so it does not cancel an active job.
            mk_bundle(31, "b" * 40, shared_in_db=True)
            work_sh = root / "w_sh"
            work_sh.mkdir()
            reg2 = ActiveProofRegistry()
            with reg2.track(0, "c" * 40, job_id=29) as (_on_prev, c_prev):
                reg2.register_bundle("alice", "L-auth", "c" * 40, kind="prove", module="Mod.A", statement_sha256=stmt_h, job_id=29)
                with reg2.track(0, "b" * 40, job_id=31) as (on_c, c_sh), \
                     patch("formal_proof.precheck"), \
                     patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                     patch("formal_proof.authorize"), \
                     patch("formal_proof.report_diagnostic"), \
                     patch("formal_proof.verify", return_value={"ok": True}):
                    judge(
                        db, None, 31, work_sh, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=subs, on_container=on_c, cancelled=c_sh,
                        on_bundle=reg2.register_bundle,
                    )
                self.assertFalse(c_prev.is_set())

            # Late older job (job 28 < active job 35) self-cancels right after register_bundle before verify.
            mk_bundle(28, "d" * 40)
            work_late = root / "w_late"
            work_late.mkdir()
            reg3 = ActiveProofRegistry()
            with reg3.track(0, "e" * 40, job_id=35) as (_on_35, c_35):
                reg3.register_bundle("alice", "L-auth", "e" * 40, kind="prove", module="Mod.A", statement_sha256=stmt_h, job_id=35)
                with reg3.track(0, "d" * 40, job_id=28) as (on_28, c_28), \
                     patch("formal_proof.precheck"), \
                     patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                     patch("formal_proof.authorize"), \
                     patch("formal_proof.verify") as verify_late:
                    with self.assertRaises(ProofCancelled):
                        judge(
                            db, None, 28, work_late, root, root, root,
                            desk_url="https://desk.example", secret=SECRET,
                            submissions_dir=subs, on_container=on_28, cancelled=c_28,
                            on_bundle=reg3.register_bundle,
                        )
                self.assertTrue(c_28.is_set())
                self.assertFalse(c_35.is_set())
                verify_late.assert_not_called()
            db.close()

    def test_v2_regressions_watermark_joint_slots_retry_rm_shared_ssot_and_guard_compat(self):
        """Regression tests for all v1 review findings:
        1) High-watermark catches late older job even after newer job has already exited track().
        2) Throttled GRH waiters hold 0 GRH permits while throttled_slots is full -> fast-track GRH runs immediately.
        3) Failed docker rm (rc=1 or TimeoutExpired) is retried on a subsequent supersede without dropping the container.
        4) Shared判定 SSOT across ticket.json, reward_intake.shared=1, and ci_job_metadata.shared=1 preserves proof.kproof
           and skips legacy 3-arg callbacks; self-cancelled unshared bundle cleans proof.kproof; duplicate refusal preserves dir.
        5) Non-standard slot guards (void-returning acquire, context-only guard) neither leak permits nor break.
        """
        import subprocess
        from threading import BoundedSemaphore, Event
        import formal_proof
        from desk_verdict import DeskRefused
        from site_runner import ActiveProofRegistry
        from verify_proof import ProofCancelled

        stmt_bytes = b"theorem t : True := trivial\n"
        stmt_h = hashlib.sha256(stmt_bytes).hexdigest()

        # 1) High-watermark survives after newer job 20 exits track(); late job 10 still self-cancels.
        reg = ActiveProofRegistry()
        with reg.track(0, "2" * 40, job_id=20):
            reg.register_bundle("alice", "L-wm", "2" * 40, kind="prove", module="Mod.WM", statement_sha256=stmt_h, job_id=20)
        with reg.track(0, "1" * 40, job_id=10) as (_on10, c10):
            reg.register_bundle("alice", "L-wm", "1" * 40, kind="prove", module="Mod.WM", statement_sha256=stmt_h, job_id=10)
            self.assertTrue(c10.is_set())
        # Same-head retry (job 10 < 20, same head "2"*40) is NOT cancelled, AND a delayed stale job 15
        # (head "3"*40 < watermark 20) self-cancels WITHOUT cancelling the active winning-head retry job 10!
        with reg.track(0, "2" * 40, job_id=10) as (_on_retry, c_retry):
            reg.register_bundle("alice", "L-wm", "2" * 40, kind="prove", module="Mod.WM", statement_sha256=stmt_h, job_id=10)
            self.assertFalse(c_retry.is_set())
            with reg.track(0, "3" * 40, job_id=15) as (_on15, c15):
                reg.register_bundle("alice", "L-wm", "3" * 40, kind="prove", module="Mod.WM", statement_sha256=stmt_h, job_id=15)
                self.assertTrue(c15.is_set())
                self.assertFalse(c_retry.is_set())
        # An already-cancelled older head still unwinding in track() cannot self-cancel a winning-head retry.
        reg_unwind = ActiveProofRegistry()
        with reg_unwind.track(0, "3" * 40, job_id=15) as (_on_u15, c_u15):
            reg_unwind.register_bundle("alice", "L-uw", "3" * 40, kind="prove", module="Mod.UW", statement_sha256=stmt_h, job_id=15)
            with reg_unwind.track(0, "2" * 40, job_id=20):
                reg_unwind.register_bundle("alice", "L-uw", "2" * 40, kind="prove", module="Mod.UW", statement_sha256=stmt_h, job_id=20)
            self.assertTrue(c_u15.is_set())
            with reg_unwind.track(0, "2" * 40, job_id=10) as (_on_u10, c_u10):
                reg_unwind.register_bundle("alice", "L-uw", "2" * 40, kind="prove", module="Mod.UW", statement_sha256=stmt_h, job_id=10)
                self.assertFalse(c_u10.is_set())
        # LRU pinning: watermarks newer than any active tracked job survive intervening unrelated completions,
        # and are pruned once that active job exits track().
        reg_lru = ActiveProofRegistry()
        with patch.object(reg_lru, "MAX_RECENT_BUNDLE_KEYS", 4):
            with reg_lru.track(0, "1" * 40, job_id=10) as (_on_l10, c_l10):
                with reg_lru.track(0, "2" * 40, job_id=20):
                    reg_lru.register_bundle("alice", "L-pin", "2" * 40, kind="prove", module="Mod.P", statement_sha256=stmt_h, job_id=20)
                for i in range(21, 28):
                    h_i = f"{i:040x}"
                    with reg_lru.track(0, h_i, job_id=i):
                        reg_lru.register_bundle("alice", f"L-other-{i}", h_i, kind="prove", module="Mod.P", statement_sha256=stmt_h, job_id=i)
                reg_lru.register_bundle("alice", "L-pin", "1" * 40, kind="prove", module="Mod.P", statement_sha256=stmt_h, job_id=10)
                self.assertTrue(c_l10.is_set())
            self.assertLessEqual(len(reg_lru._latest_bundle_jobs), 4)

        # 2) Three throttled GRH waiters blocked on full throttled_slots(2) hold 0/3 GRH permits -> fast-track GRH enters!
        grh_sem = BoundedSemaphore(3)
        throttled_sem = BoundedSemaphore(2)
        throttled_sem.acquire()
        throttled_sem.acquire()
        waiter_cancel = Event()
        waiter_started = [Event() for _ in range(3)]
        waiter_results = []

        def throttled_grh_waiter(idx):
            try:
                waiter_started[idx].set()
                with formal_proof._acquire_slots(grh_sem, throttled_sem, cancelled=waiter_cancel, poll_interval=0.02):
                    waiter_results.append("entered")
            except ProofCancelled:
                waiter_results.append("cancelled")

        threads = [Thread(target=throttled_grh_waiter, args=(i,), daemon=True) for i in range(3)]
        for t in threads:
            t.start()
        for ev in waiter_started:
            self.assertTrue(ev.wait(timeout=2))
        time.sleep(0.1)
        # Fast-track GRH job (needs only grh_sem) acquires immediately while throttled_sem is still full!
        fast_entered = False
        with formal_proof._acquire_slots(grh_sem, None, cancelled=Event(), poll_interval=0.02):
            fast_entered = True
        self.assertTrue(fast_entered)
        waiter_cancel.set()
        for t in threads:
            t.join(timeout=2)
            self.assertFalse(t.is_alive())
        self.assertEqual(waiter_results, ["cancelled", "cancelled", "cancelled"])
        # All 3 GRH permits cleanly free.
        for _ in range(3):
            self.assertTrue(grh_sem.acquire(blocking=False))
        for _ in range(3):
            grh_sem.release()
        throttled_sem.release()
        throttled_sem.release()

        # 3) Failed docker rm (rc=1) is retried on a subsequent supersede and marks removed once rc=0.
        reg_rm = ActiveProofRegistry()
        rm_calls = []

        def flaky_docker_rm(cmd, **kwargs):
            rc = 1 if len(rm_calls) == 0 else 0
            rm_calls.append((cmd[-1], rc))
            return subprocess.CompletedProcess(cmd, rc)

        with patch("site_runner.subprocess.run", side_effect=flaky_docker_rm):
            with reg_rm.track(0, "1" * 40, job_id=10) as (on_c10, _c10):
                on_c10("c-retry", True)
                reg_rm.register_bundle("alice", "L-rm", "1" * 40, kind="prove", module="Mod.RM", statement_sha256=stmt_h, job_id=10)
                with reg_rm.track(0, "2" * 40, job_id=11):
                    reg_rm.register_bundle("alice", "L-rm", "2" * 40, kind="prove", module="Mod.RM", statement_sha256=stmt_h, job_id=11)
                with reg_rm.track(0, "3" * 40, job_id=12):
                    reg_rm.register_bundle("alice", "L-rm", "3" * 40, kind="prove", module="Mod.RM", statement_sha256=stmt_h, job_id=12)
                # Third supersede should NOT re-run docker rm once rc=0 was observed.
                with reg_rm.track(0, "4" * 40, job_id=13):
                    reg_rm.register_bundle("alice", "L-rm", "4" * 40, kind="prove", module="Mod.RM", statement_sha256=stmt_h, job_id=13)
        self.assertEqual(rm_calls, [("c-retry", 1), ("c-retry", 0)])

        # 3b) Concurrent overlapping supersedes (bundle AND PR):
        # - when first rm succeeds (rc=0), overlapping supersede deduplicates to 1 rm call;
        # - when first rm fails (rc=1 or TimeoutExpired), overlapping supersede coalesces into a serial retry
        #   immediately after the first call returns so no cancellation request is dropped;
        # - missing/None returncode is not treated as confirmed removal.
        from types import SimpleNamespace
        for lane in ("bundle", "pr"):
            for first_mode in ("ok", "nonzero", "timeout"):
                reg_conc = ActiveProofRegistry()
                rm_entered = Event()
                rm_release = Event()
                conc_calls = []

                def blocking_rm(cmd, **kwargs):
                    conc_calls.append(cmd[-1])
                    if len(conc_calls) == 1:
                        rm_entered.set()
                        self.assertTrue(rm_release.wait(timeout=3))
                        if first_mode == "timeout":
                            raise subprocess.TimeoutExpired(cmd, 15)
                        return subprocess.CompletedProcess(cmd, 0 if first_mode == "ok" else 1)
                    return subprocess.CompletedProcess(cmd, 0)

                with patch("site_runner.subprocess.run", side_effect=blocking_rm):
                    with reg_conc.track(501 if lane == "pr" else 0, "1" * 40, job_id=10) as (on_c, c_orig):
                        if lane == "bundle":
                            reg_conc.register_bundle("alice", "L-conc", "1" * 40, kind="prove", module="Mod.C", statement_sha256=stmt_h, job_id=10)
                        on_c("c-same", True)
                        def trigger(jid, h):
                            if lane == "pr":
                                reg_conc.supersede(501, h)
                            else:
                                with reg_conc.track(0, h, job_id=jid):
                                    reg_conc.register_bundle("alice", "L-conc", h, kind="prove", module="Mod.C", statement_sha256=stmt_h, job_id=jid)
                        t1 = Thread(target=trigger, args=(15, "2" * 40), daemon=True)
                        t1.start()
                        self.assertTrue(rm_entered.wait(timeout=3))
                        trigger(20, "3" * 40)
                        self.assertEqual(conc_calls, ["c-same"])
                        rm_release.set()
                        t1.join(timeout=3)
                        self.assertFalse(t1.is_alive())
                        self.assertTrue(c_orig.is_set())
                        expected = ["c-same"] if first_mode == "ok" else ["c-same", "c-same"]
                        self.assertEqual(conc_calls, expected)
                        trigger(25, "4" * 40)
                        self.assertEqual(conc_calls, expected)

        for fake_res, expected_calls in ((None, 2), (SimpleNamespace(returncode=None), 2), (SimpleNamespace(returncode=0), 1)):
            reg_rc = ActiveProofRegistry()
            with reg_rc.track(601, "1" * 40, job_id=1) as (on_rc, _c_rc), \
                 patch("site_runner.subprocess.run", return_value=fake_res) as rc_mock:
                on_rc("c-rc", True)
                reg_rc.supersede(601, "2" * 40)
                reg_rc.supersede(601, "3" * 40)
            self.assertEqual(rc_mock.call_count, expected_calls)

        # 3c) Batch removal fairness & exception cleanup: a failing container A re-queued by overlapping
        # supersedes does NOT starve container B; an unexpected exception on A releases B from removing_containers.
        reg_fair = ActiveProofRegistry()
        fair_entered, fair_release = Event(), Event()
        fair_calls = []

        def fair_rm(cmd, **kwargs):
            name = cmd[-1]
            fair_calls.append(name)
            if len(fair_calls) == 1:
                fair_entered.set()
                self.assertTrue(fair_release.wait(timeout=3))
                return subprocess.CompletedProcess(cmd, 1)
            return subprocess.CompletedProcess(cmd, 0)

        with patch("site_runner.subprocess.run", side_effect=fair_rm):
            with reg_fair.track(602, "1" * 40, job_id=1) as (on_a, _ca), \
                 reg_fair.track(602, "2" * 40, job_id=2) as (on_b, _cb):
                on_a("c-a", True)
                on_b("c-b", True)
                t_fair = Thread(target=lambda: reg_fair.supersede(602, "3" * 40), daemon=True)
                t_fair.start()
                self.assertTrue(fair_entered.wait(timeout=3))
                reg_fair.supersede(602, "4" * 40)
                fair_release.set()
                t_fair.join(timeout=3)
                self.assertFalse(t_fair.is_alive())
        self.assertEqual(fair_calls[:2], ["c-a", "c-b"])
        self.assertEqual(fair_calls.count("c-b"), 1)
        self.assertEqual(fair_calls.count("c-a"), 2)

        reg_exc = ActiveProofRegistry()
        exc_calls = []

        def failing_first_rm(cmd, **kwargs):
            name = cmd[-1]
            exc_calls.append(name)
            if len(exc_calls) == 1:
                raise RuntimeError("boom on first")
            return subprocess.CompletedProcess(cmd, 0)

        with patch("site_runner.subprocess.run", side_effect=failing_first_rm):
            with reg_exc.track(603, "1" * 40, job_id=1) as (on_e1, _ce1), \
                 reg_exc.track(603, "2" * 40, job_id=2) as (on_e2, _ce2):
                on_e1("c-e1", True)
                on_e2("c-e2", True)
                with self.assertRaises(RuntimeError):
                    reg_exc.supersede(603, "3" * 40)
                reg_exc.supersede(603, "4" * 40)
        self.assertEqual(exc_calls, ["c-e1", "c-e1", "c-e2"])

        # 4) Shared SSOT (reward_intake + ci_job_metadata.shared=1), proof.kproof retention, legacy 3-arg callback skip,
        # self-cancelled unshared kproof cleanup, and duplicate/pending-retry refusal preserving submissions/<head>.
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subs = root / "submissions"
            db = sqlite3.connect(":memory:")
            event_jobs.initialize(db)
            db.execute("CREATE TABLE IF NOT EXISTS ci_job_metadata (job_id INTEGER PRIMARY KEY, handle TEXT, gap TEXT, shared INTEGER)")

            def mk_bundle(jid, sub, *, with_kp=True, intake_shared=False, meta_shared=False):
                bdir = subs / sub
                bdir.mkdir(parents=True, exist_ok=True)
                (bdir / "proof.lean").write_bytes(stmt_bytes)
                if with_kp:
                    (bdir / "proof.kproof").write_bytes(b"KPRF\x01\x00")
                (bdir / "ticket.json").write_text(json.dumps({
                    "v": 1, "submission_id": sub, "handle": "alice", "gap": "L-sh",
                    "kind": "prove", "module": "Mod.SH", "statement_sha256": stmt_h, "shared_rewards": False,
                }), encoding="utf-8")
                with db:
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)", (jid, sub, f"bundle:slow:{sub}", f"u:{jid}"))
                    if intake_shared:
                        db.execute("INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,?)",
                                   (sub, "L-sh", "f" * 64, 100 + jid, jid))
                    if meta_shared:
                        db.execute("INSERT INTO ci_job_metadata (job_id, handle, gap, shared) VALUES (?, 'alice', 'L-sh', 1)", (jid,))

            def fake_prep(bdir, base, work):
                (work / "gap.id").write_text("L-sh\n")
                (work / "statement.txt").write_bytes(stmt_bytes)
                (work / "task.kind").write_text("prove\n")
                (work / "pr.module").write_text("Mod.SH\n")
                if (bdir / "proof.kproof").exists():
                    (work / "proof.kproof").write_bytes((bdir / "proof.kproof").read_bytes())
                return "Mod/SH.lean"

            # 4a) reward_intake-only AND ci_job_metadata-only shared bundles keep proof.kproof AND skip legacy 3-arg on_bundle.
            legacy_calls = []
            for jid, sub, kw in (
                (41, "a" * 40, {"intake_shared": True}),
                (42, "b" * 40, {"meta_shared": True}),
            ):
                mk_bundle(jid, sub, **kw)
                w = root / f"w{jid}"
                w.mkdir()
                with patch("formal_proof.precheck"), \
                     patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                     patch("formal_proof.authorize"), \
                     patch("formal_proof.report_diagnostic"), \
                     patch("formal_proof.verify", return_value={"ok": True}):
                    judge(
                        db, None, jid, w, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=subs,
                        on_bundle=lambda h, g, s: legacy_calls.append((h, g, s)),
                    )
                self.assertTrue((subs / sub / "proof.kproof").is_file())
            self.assertEqual(legacy_calls, [])

            # 4b) Self-cancelled bundle cleans its temporary work copy while keeping submissions/<head> intact
            # so a valid same-head re-upload/retry (after non-terminal ERROR) never loses proof.kproof.
            mk_bundle(43, "c" * 40)
            w43 = root / "w43"
            w43.mkdir()
            reg_self = ActiveProofRegistry()
            with reg_self.track(0, "d" * 40, job_id=50):
                reg_self.register_bundle("alice", "L-sh", "d" * 40, kind="prove", module="Mod.SH", statement_sha256=stmt_h, job_id=50)
            with reg_self.track(0, "c" * 40, job_id=43) as (on43, c43), \
                 patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                 patch("formal_proof.authorize"):
                with self.assertRaises(ProofCancelled):
                    judge(
                        db, None, 43, w43, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=subs, on_container=on43, cancelled=c43,
                        on_bundle=reg_self.register_bundle,
                    )
            self.assertFalse((w43 / "proof.kproof").exists())
            self.assertTrue((subs / ("c" * 40) / "proof.kproof").is_file())

            # 4b2) Unshared bundle passing Stage-1 KProof and then cancelled while waiting on slots ALSO
            # keeps submissions/<head>/proof.kproof intact (only terminal ACCEPTED unlinks proof.kproof).
            mk_bundle(430, "0" * 40)
            w430 = root / "w430"
            w430.mkdir()
            kp_ok = MagicMock()
            kp_ok.verify_kproof.return_value = {"rests_on": [], "defs": []}
            busy_grh = BoundedSemaphore(1)
            busy_grh.acquire()
            c430 = Event()

            def cancel_soon():
                time.sleep(0.05)
                c430.set()

            with patch.object(formal_proof, "SLOT_WAIT_POLL_SECONDS", 0.02), \
                 patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_kernel_verified", return_value={"throttled": False}), \
                 patch("formal_proof.grh_reached", return_value=True):
                Thread(target=cancel_soon, daemon=True).start()
                with self.assertRaises(ProofCancelled):
                    judge(
                        db, None, 430, w430, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=subs, kproof_worker=kp_ok,
                        grh_slots=busy_grh, cancelled=c430,
                    )
            busy_grh.release()
            self.assertFalse((w430 / "proof.kproof").exists())
            self.assertTrue((subs / ("0" * 40) / "proof.kproof").is_file())

            # 4c) Duplicate same-head DeskRefused preserves submissions/<head> while another job is alive
            # (ABORTED with fresh heartbeat, SUCCESS pending publication, or FAILURE with undelivered ERROR),
            # but once the prior shared attempt is fully terminal (FAILURE, no heartbeat, delivered ERROR),
            # a terminal REJECTED retry cleanly reclaims submissions/<head>.
            db.execute("""CREATE TABLE IF NOT EXISTS jenkins_dispatches (
                job_id INTEGER PRIMARY KEY, jenkins_job TEXT NOT NULL, queue_id INTEGER,
                build_number INTEGER, result TEXT
            )""")
            db.execute("""CREATE TABLE IF NOT EXISTS active_formal_jobs (
                job_id INTEGER PRIMARY KEY, heartbeat_at INTEGER NOT NULL
            )""")
            for idx, (other_result, head_char, add_hb) in enumerate((("ABORTED", "e", True), ("SUCCESS", "f", False), ("FAILURE", "9", False))):
                dup_head = head_char * 40
                jid_owner = 44 + idx * 2
                jid_dup = 45 + idx * 2
                mk_bundle(jid_owner, dup_head, intake_shared=(other_result == "FAILURE"))
                with db:
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'proof', ?, 1, ?)", (jid_owner, 100 + jid_owner, other_result))
                    if add_hb:
                        db.execute("INSERT INTO active_formal_jobs VALUES (?, ?)", (jid_owner, int(time.time())))
                    if other_result == "FAILURE":
                        r_own = event_jobs.desk_run_id(db, jid_owner)
                        db.execute("INSERT INTO desk_outbox (run, attempt, payload, delivered) VALUES (?, 1, ?, 0)",
                                   (r_own, json.dumps({"verdict": "ERROR", "run_id": r_own}).encode()))
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (jid_dup, dup_head, f"bundle:fast:{dup_head}", f"u{jid_dup}"))
                w_dup = root / f"w{jid_dup}"
                w_dup.mkdir()
                with patch("formal_proof.precheck"), \
                     patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                     patch("formal_proof.authorize", side_effect=DeskRefused("head_already_authorized")), \
                     patch("formal_proof.report_diagnostic"):
                    with self.assertRaises(ProofRefused):
                        judge(
                            db, None, jid_dup, w_dup, root, root, root,
                            desk_url="https://desk.example", secret=SECRET,
                            submissions_dir=subs,
                        )
                self.assertTrue((subs / dup_head / "proof.lean").is_file())
            # Terminal shared retry: prior job 62 has no heartbeat + delivered ERROR -> final REJECTED retry 63
            # reclaims bundle BOTH when job 62's Jenkins result is FAILURE and when it is still NULL (uncollected)!
            for j_old, j_new, h_char, old_jenkins_res in ((62, 63, "7", "FAILURE"), (64, 65, "6", None)):
                term_head = h_char * 40
                mk_bundle(j_old, term_head, intake_shared=True)
                run_old = event_jobs.desk_run_id(db, j_old)
                with db:
                    db.execute("INSERT INTO jenkins_dispatches VALUES (?, 'proof', ?, 1, ?)", (j_old, 100 + j_old, old_jenkins_res))
                    db.execute("INSERT INTO desk_outbox (run, attempt, payload, delivered) VALUES (?, 1, ?, 1)",
                               (run_old, json.dumps({"verdict": "ERROR", "run_id": run_old}).encode()))
                    db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                               (j_new, term_head, f"bundle:slow:{term_head}:retry:{j_old}", f"u{j_new}"))
                w_new = root / f"w{j_new}"
                w_new.mkdir()
                with patch("formal_proof.precheck"), \
                     patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                     patch("formal_proof.authorize"), \
                     patch("formal_proof.report_diagnostic"), \
                     patch("formal_proof.verify", side_effect=formal_proof.ProofRejected("rejected")):
                    judge(
                        db, None, j_new, w_new, root, root, root,
                        desk_url="https://desk.example", secret=SECRET,
                        submissions_dir=subs,
                    )
                self.assertFalse((subs / term_head).exists())
            # Also preserve submissions/<head> when a sole shared-reward job already has an undelivered ERROR.
            sole_head = "8" * 40
            mk_bundle(60, sole_head, intake_shared=True)
            run60 = event_jobs.desk_run_id(db, 60)
            with db:
                db.execute(
                    "INSERT INTO desk_outbox (run, attempt, payload, delivered) VALUES (?, 1, ?, 0)",
                    (run60, json.dumps({"verdict": "ERROR", "run_id": run60}).encode()),
                )
            formal_proof._remove_bundle_if_unused(db, 60, sole_head, subs / sole_head)
            self.assertTrue((subs / sole_head / "proof.lean").is_file())

            # 4d) Best-effort post-verdict cleanup I/O failure NEVER overrides persisted ACCEPTED/REJECTED verdict
            # (so runner exit code stays 0/1 and ACCEPTED builds remain eligible for merge_proofs).
            io_head_ok = "5" * 40
            mk_bundle(66, io_head_ok)
            w66 = root / "w66"
            w66.mkdir()
            orig_unlink = Path.unlink

            def fail_kproof_unlink(path_self, *args, **kwargs):
                if path_self == subs / io_head_ok / "proof.kproof":
                    raise OSError("EIO removing kproof")
                return orig_unlink(path_self, *args, **kwargs)

            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_diagnostic"), \
                 patch("formal_proof.verify", return_value={"ok": True}), \
                 patch.object(Path, "unlink", fail_kproof_unlink):
                run66 = judge(
                    db, None, 66, w66, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=subs,
                )
            p66 = json.loads(db.execute("SELECT payload FROM desk_outbox WHERE run=? AND attempt=1", (run66,)).fetchone()[0])
            self.assertEqual(p66["verdict"], "ACCEPTED")
            self.assertTrue((subs / io_head_ok / "proof.lean").is_file())

            io_head_rej = "4" * 40
            mk_bundle(67, io_head_rej)
            w67 = root / "w67"
            w67.mkdir()
            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_diagnostic"), \
                 patch("formal_proof.verify", side_effect=formal_proof.ProofRejected("rejected")), \
                 patch("formal_proof._remove_bundle_if_unused", side_effect=OSError("EIO removing bundle")):
                run67 = judge(
                    db, None, 67, w67, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=subs,
                )
            p67 = json.loads(db.execute("SELECT payload FROM desk_outbox WHERE run=? AND attempt=1", (run67,)).fetchone()[0])
            self.assertEqual(p67["verdict"], "REJECTED")

            # Stage-1 KProof REJECTED whose finally unlink of work/proof.kproof raises OSError also keeps REJECTED (exit 1).
            io_head_s1 = "3" * 40
            mk_bundle(68, io_head_s1)
            w68 = root / "w68"
            w68.mkdir()
            kp_rej = MagicMock()
            kp_rej.verify_kproof.side_effect = formal_proof.ProofRejected("REJECTED (kproof): bad term")

            def fail_work_kproof_unlink(path_self, *args, **kwargs):
                if path_self == w68 / "proof.kproof":
                    raise OSError("EIO removing temp work kproof")
                return orig_unlink(path_self, *args, **kwargs)

            with patch("formal_proof.precheck"), \
                 patch("formal_proof.prepare_bundle", side_effect=fake_prep), \
                 patch("formal_proof.authorize"), \
                 patch("formal_proof.report_diagnostic"), \
                 patch.object(Path, "unlink", fail_work_kproof_unlink):
                run68 = judge(
                    db, None, 68, w68, root, root, root,
                    desk_url="https://desk.example", secret=SECRET,
                    submissions_dir=subs, kproof_worker=kp_rej,
                )
            p68 = json.loads(db.execute("SELECT payload FROM desk_outbox WHERE run=? AND attempt=1", (run68,)).fetchone()[0])
            self.assertEqual(p68["verdict"], "REJECTED")
            db.close()

        # 5) Custom context-manager guard whose acquire(blocking, timeout) returns None keeps __enter__/__exit__
        # semantics in both FULL (never bypasses or over-releases) and FREE (enters cleanly, no permit leak) states;
        # broken Semaphore subclasses returning None still fail closed with TypeError.
        class VoidTimeoutGuard:
            def __init__(self):
                self.sem = BoundedSemaphore(1)
            def acquire(self, blocking=True, timeout=None):
                self.sem.acquire(blocking=blocking, timeout=timeout)
            def release(self):
                self.sem.release()
            def __enter__(self):
                self.acquire()
            def __exit__(self, *args):
                self.release()

        for position in ("first", "second"):
            # Free state: enters and releases cleanly without leaking its permit or raising TypeError.
            vg_free = VoidTimeoutGuard()
            peer = BoundedSemaphore(1)
            entered_free = False
            slots_free = [vg_free, peer] if position == "first" else [peer, vg_free]
            with formal_proof._acquire_slots(*slots_free, cancelled=Event(), poll_interval=0.01):
                entered_free = True
            self.assertTrue(entered_free)
            self.assertTrue(vg_free.sem.acquire(blocking=False))
            vg_free.sem.release()
            self.assertTrue(peer.acquire(blocking=False))
            peer.release()

            # Full state: blocks cleanly without bypassing or over-releasing, and holds 0 peer permits while waiting.
            vg = VoidTimeoutGuard()
            self.assertTrue(vg.sem.acquire(blocking=False))
            peer_full = BoundedSemaphore(1)
            entered_ev = Event()
            done_ev = Event()
            slots_full = [vg] if position == "first" else [peer_full, vg]

            def run_full():
                with formal_proof._acquire_slots(*slots_full, cancelled=Event(), poll_interval=0.01):
                    entered_ev.set()
                done_ev.set()

            t_full = Thread(target=run_full, daemon=True)
            t_full.start()
            self.assertFalse(entered_ev.wait(timeout=0.08))
            self.assertTrue(peer_full.acquire(blocking=False))
            peer_full.release()
            vg.sem.release()  # original holder releases cleanly without ValueError
            self.assertTrue(done_ev.wait(timeout=2))
            t_full.join(timeout=2)
            self.assertFalse(t_full.is_alive())
            self.assertTrue(vg.sem.acquire(blocking=False))
            self.assertFalse(vg.sem.acquire(blocking=False))
            vg.sem.release()

        class BrokenSemaphore(BoundedSemaphore):
            def acquire(self, blocking=True, timeout=None):
                super().acquire(blocking=blocking, timeout=timeout)
                return None

        bs = BrokenSemaphore(1)
        bs.acquire(blocking=False)
        with self.assertRaises(TypeError):
            with formal_proof._acquire_slots(bs, cancelled=Event(), poll_interval=0.01):
                pass
        bs.release()

        # Pure timed guard (acquire/release only, no __enter__/__exit__) also works when cancelled=None.
        class PureTimedGuard:
            def __init__(self):
                self.sem = BoundedSemaphore(1)
            def acquire(self, blocking=True, timeout=None):
                return self.sem.acquire(blocking=blocking, timeout=timeout)
            def release(self):
                self.sem.release()

        pt = PureTimedGuard()
        with formal_proof._acquire_slots(pt, cancelled=None, poll_interval=0.01):
            self.assertFalse(pt.sem.acquire(blocking=False))
        self.assertTrue(pt.sem.acquire(blocking=False))
        pt.sem.release()


if __name__ == "__main__":
    unittest.main()
