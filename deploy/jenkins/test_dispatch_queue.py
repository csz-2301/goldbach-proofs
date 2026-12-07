"""Unit and integration tests for pluggable dispatch queueing policies."""

from contextlib import closing
import hashlib
import hmac
from io import BytesIO
import json
import os
from pathlib import Path
import sqlite3
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import MagicMock, patch
from urllib.error import HTTPError

ROOT = Path(__file__).resolve().parents[2]
JENKINS_DIR = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(JENKINS_DIR) not in sys.path:
    sys.path.insert(0, str(JENKINS_DIR))

import desk_outbox
import dispatch_cycle
import event_jobs
import failure_archive
import jenkins_dispatch
from dispatch_queue import (
    FifoQueuePolicy,
    QueuedJob,
    UserProblemRoundRobinPolicy,
    build_policy,
)

TEST_SECRET = b"desk-secret-32-bytes-minimum-key!!"
AUTH_JOBS = {"authoritative": "goldbach-formal-isolated"}
AUTH_PR_JOBS = {"authoritative": "goldbach-formal-isolated", "authoritative-pr": "goldbach-formal-isolated"}


def make_job(
    job_id: int,
    user: str,
    problem: str,
    *,
    lane: str = "slow_bundle",
    dedup: bool = True,
    pr: int = 0,
    handle: str = "",
    gap: str = "",
) -> QueuedJob:
    sha = f"{job_id:040x}"
    trigger = f"bundle:{'fast' if lane == 'fast' else 'slow'}:{sha}" if pr == 0 else str(job_id)
    return QueuedJob(
        job_id=job_id,
        kind="authoritative",
        sha=sha,
        pr=pr,
        trigger=trigger,
        name="goldbach-formal-isolated",
        lane=lane,
        user=user,
        problem=problem,
        dedup=dedup,
        handle=handle or user.removeprefix("user:"),
        gap=gap or problem,
    )


class DispatchQueuePolicyUnitTests(unittest.TestCase):
    def test_round_robin_ordered_map_fairness_and_empty_user_eviction(self):
        policy = UserProblemRoundRobinPolicy()
        for job in (
            make_job(1, "user:alice", "G1"),
            make_job(2, "user:alice", "G2"),
            make_job(3, "user:alice", "G3"),
            make_job(4, "user:bob", "H1"),
            make_job(5, "user:carol", "R1"),
            make_job(6, "user:carol", "R2"),
        ):
            self.assertEqual(policy.enqueue(job), [])

        self.assertEqual(policy.snapshot_state()["user_order"], ["user:alice", "user:bob", "user:carol"])
        self.assertEqual(len(policy), 6)

        self.assertEqual(policy.pop_next().job_id, 1)
        self.assertEqual(policy.snapshot_state()["user_order"], ["user:bob", "user:carol", "user:alice"])

        self.assertEqual(policy.pop_next().job_id, 4)
        self.assertEqual(policy.snapshot_state()["user_order"], ["user:carol", "user:alice"])

        self.assertEqual(policy.pop_next().job_id, 5)
        self.assertEqual(policy.snapshot_state()["user_order"], ["user:alice", "user:carol"])

        self.assertEqual(policy.enqueue(make_job(7, "user:bob", "H2")), [])
        self.assertEqual(policy.snapshot_state()["user_order"], ["user:alice", "user:carol", "user:bob"])

        remaining = []
        while not policy.is_empty():
            remaining.append(policy.pop_next().job_id)
        self.assertEqual(remaining, [2, 6, 7, 3])
        self.assertEqual(policy.snapshot_state()["user_order"], [])
        self.assertIsNone(policy.pop_next())
        self.assertIsNone(policy.peek_next())

    def test_duplicate_user_problem_overwrites_in_place_and_returns_superseded(self):
        policy = UserProblemRoundRobinPolicy()
        j1 = make_job(10, "user:saladday", "L-gap-1")
        j2 = make_job(11, "user:saladday", "L-gap-2")
        j3 = make_job(12, "user:saladday", "L-gap-1")
        j4 = make_job(13, "user:saladday", "L-gap-1")

        self.assertEqual(policy.enqueue(j1), [])
        self.assertEqual(policy.enqueue(j2), [])
        self.assertEqual(policy.enqueue(j3), [j1])
        self.assertEqual(policy.enqueue(j4), [j3])
        self.assertEqual(len(policy), 2)

        self.assertEqual(policy.pop_next().job_id, 13)
        self.assertEqual(policy.pop_next().job_id, 11)
        self.assertTrue(policy.is_empty())

        newer = make_job(20, "user:saladday", "L-gap-3")
        older = make_job(19, "user:saladday", "L-gap-3")
        self.assertEqual(policy.enqueue(newer), [])
        self.assertEqual(policy.enqueue(older), [older])
        self.assertEqual(policy.pop_next().job_id, 20)

    def test_non_dedup_jobs_are_not_overwritten(self):
        policy = UserProblemRoundRobinPolicy()
        self.assertEqual(policy.enqueue(make_job(1, "user:alice", "L-shared", dedup=False)), [])
        self.assertEqual(policy.enqueue(make_job(2, "user:alice", "L-shared", dedup=False)), [])
        self.assertEqual(len(policy), 2)
        self.assertEqual([policy.pop_next().job_id, policy.pop_next().job_id], [1, 2])

    def test_skip_next_drops_head_without_losing_user_turn(self):
        policy = UserProblemRoundRobinPolicy()
        policy.enqueue(make_job(1, "user:alice", "G1"))
        policy.enqueue(make_job(2, "user:alice", "G2"))
        policy.enqueue(make_job(3, "user:bob", "H1"))

        self.assertEqual(policy.skip_next().job_id, 1)
        self.assertEqual(policy.snapshot_state()["user_order"], ["user:alice", "user:bob"])
        self.assertEqual(policy.pop_next().job_id, 2)
        self.assertEqual(policy.snapshot_state()["user_order"], ["user:bob"])
        self.assertEqual(policy.pop_next().job_id, 3)

    def test_snapshot_and_restore_preserves_user_and_problem_order_across_cycles(self):
        cycle1 = UserProblemRoundRobinPolicy()
        for job in (
            make_job(10, "user:alice", "X"),
            make_job(11, "user:alice", "Y"),
            make_job(12, "user:alice", "X"),
            make_job(13, "user:bob", "B1"),
        ):
            cycle1.enqueue(job)
        saved = cycle1.snapshot_state()
        self.assertEqual(
            saved,
            {
                "user_order": ["user:alice", "user:bob"],
                "problem_orders": {"user:alice": ["X", "Y"], "user:bob": ["B1"]},
            },
        )

        cycle2 = UserProblemRoundRobinPolicy()
        cycle2.restore_state(saved)
        for job in (
            make_job(11, "user:alice", "Y"),
            make_job(12, "user:alice", "X"),
            make_job(13, "user:bob", "B1"),
        ):
            cycle2.enqueue(job)
        self.assertEqual(cycle2.snapshot_state()["problem_orders"]["user:alice"], ["X", "Y"])
        self.assertEqual([cycle2.pop_next().job_id for _ in range(3)], [12, 13, 11])

    def test_fifo_policy_and_factory(self):
        fifo = FifoQueuePolicy()
        for job in (make_job(1, "user:a", "G1"), make_job(2, "user:a", "G1"), make_job(3, "user:b", "G2")):
            self.assertEqual(fifo.enqueue(job), [])
        self.assertEqual([fifo.pop_next().job_id for _ in range(3)], [1, 2, 3])
        self.assertIsInstance(build_policy("round_robin"), UserProblemRoundRobinPolicy)
        self.assertIsInstance(build_policy("fifo"), FifoQueuePolicy)
        with patch.dict(os.environ, {"GOLDBACH_DISPATCH_QUEUE_POLICY": "fifo"}):
            self.assertIsInstance(build_policy(), FifoQueuePolicy)
        with self.assertRaises(ValueError):
            build_policy("unknown_strategy")


class JenkinsDispatchQueueIntegrationTests(unittest.TestCase):
    def _open_db(self, path=":memory:", *, outbox=False, archive=False):
        db = sqlite3.connect(str(path), timeout=15)
        event_jobs.initialize(db)
        jenkins_dispatch.initialize(db)
        if outbox:
            desk_outbox.initialize(db)
        if archive:
            failure_archive.setup(db)
        return closing(db)

    def _write_bundle(
        self,
        db,
        submissions_dir,
        job_id,
        handle,
        gap,
        *,
        lane="slow",
        task_kind="prove",
        module="Conjectures.Goldbach.Demo",
        statement_sha256="a" * 64,
        shared_in_ticket=False,
        shared_in_db=False,
        write_metadata=True,
        sha=None,
    ):
        sub = sha or f"{job_id:040x}"
        bdir = Path(submissions_dir) / sub
        bdir.mkdir(parents=True, exist_ok=True)
        (bdir / "proof.lean").write_text("theorem demo : True := trivial\n", encoding="utf-8")
        ticket = {
            "v": 1,
            "handle": handle,
            "gap": gap,
            "kind": task_kind,
            "module": module,
            "statement_sha256": statement_sha256,
            "submission_id": sub,
            "shared_rewards": shared_in_ticket,
        }
        (bdir / "ticket.json").write_text(json.dumps(ticket), encoding="utf-8")
        with db:
            db.execute(
                "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                (job_id, sub, f"bundle:{lane}:{sub}", f"upload:{sub}"),
            )
            if write_metadata:
                event_jobs.record_job_metadata(
                    db, job_id,
                    handle=handle, gap=gap, task_kind=task_kind,
                    module=module, statement_sha256=statement_sha256,
                )
            if shared_in_db:
                db.execute(
                    "INSERT INTO reward_intake(submission,gap,source_sha256,received_at,shared,job_id) VALUES (?,?,?,?,1,?)",
                    (sub, gap, "f" * 64, 100 + job_id, job_id),
                )
        return sub

    def _fill_slots(self, db, *, fast=0, slow=0, start_id=1):
        jid = start_id
        with db:
            for lane, count in (("fast", fast), ("slow", slow)):
                for _ in range(count):
                    sub = f"{jid:040x}"
                    db.execute(
                        "INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, ?)",
                        (jid, sub, f"bundle:{lane}:{sub}", f"u:{jid}"),
                    )
                    db.execute(
                        "INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', ?, ?, NULL)",
                        (jid, 100 + jid, 200 + jid),
                    )
                    jid += 1

    def _dispatch_ids(self, db, submissions_dir=None, *, jobs=None, prepare=None, hook=None):
        dispatched = []
        client = MagicMock()

        def enqueue(name, params):
            jid = params["CI_JOB_ID"]
            dispatched.append(jid)
            if hook is not None:
                hook(name, params)
            return 1000 + jid

        client.enqueue.side_effect = enqueue
        jenkins_dispatch.dispatch(
            db, client, jobs or AUTH_JOBS, prepare=prepare, submissions_dir=submissions_dir,
        )
        return dispatched

    def _mark_superseded(
        self,
        db,
        old_job_id,
        old_head,
        *,
        new_job_id=99,
        new_head="9" * 40,
        handle="alice",
        gap="L-g",
        module="Mod.G",
        notified=0,
        protected=1,
        with_outbox_row=True,
    ):
        with db:
            db.execute(
                "INSERT INTO jenkins_dispatches VALUES (?, 'goldbach-formal-isolated', NULL, NULL, 'SUPERSEDED')",
                (old_job_id,),
            )
            if with_outbox_row:
                db.execute(
                    """INSERT INTO jenkins_dispatch_superseded
                       (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                        task_kind, module, statement_sha256, notified, protected)
                       VALUES (?, ?, 0, ?, ?, ?, ?, 'prove', ?, ?, ?, ?)""",
                    (old_job_id, new_job_id, old_head, new_head, handle, gap, module, "a" * 64, notified, protected),
                )

    def _make_desk(self, db_path, gap, module):
        from deploy.desk import Desk

        return Desk(
            db_path,
            [{
                "id": gap,
                "module": module,
                "file": f"lean/{module.replace('.', '/')}.lean",
                "statement": "True",
                "kind": "prove",
            }],
            secret=TEST_SECRET,
            slug="goldbach",
        )

    def _desk_supersede(self, desk, body, *, secret=TEST_SECRET):
        raw = json.dumps(body, ensure_ascii=False).encode("utf-8")
        sig = "sha256=" + hmac.new(secret, raw, hashlib.sha256).hexdigest()
        return desk.dispatch("/api/desk/supersede", body, {"X-Goldbach-Signature": sig}, "127.0.0.1", raw)

    def _insert_lease(
        self, desk, token, gap, handle, pr, head, *,
        kind="prove", module="Conjectures.Goldbach.Demo", statement_sha256="a" * 64, run_id=None, now=None,
    ):
        ts = int(time.time()) if now is None else now
        with desk.transaction(write=True) as conn:
            conn.execute(
                """INSERT INTO goldbach_leases
                   (token_hash, gap, kind, handle, ip_key, claimed_at, expires_at, absolute_expires_at,
                    pr, head, submitted_at, run_id, statement_sha256, target_module)
                   VALUES (?, ?, ?, ?, '127.0.0.1', ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                (desk.token_hash(token), gap, kind, handle, ts - 60, ts + 3600, ts + 7200,
                 pr, head, ts - 30, run_id, statement_sha256, module),
            )

    def _put_upload(
        self, db_path, subs_dir, submission_id, *,
        proof_bytes=b"example : True := trivial\n", kproof_bytes=None,
        gap="L-u", handle="alice", module="Mod.U",
    ):
        from test_private_pipeline import receive_webhook as webhook_mod, make_upload_ticket, SECRET as WEBHOOK_SECRET

        ticket = {
            "v": 1,
            "submission_id": submission_id,
            "source_sha256": hashlib.sha256(proof_bytes).hexdigest(),
            "expires_at": int(time.time()) + 300,
            "gap": gap,
            "handle": handle,
            "kind": "prove",
            "module": module,
            "statement_sha256": "a" * 64,
            "throttled": False,
        }
        if kproof_bytes is not None:
            ticket["kproof_sha256"] = hashlib.sha256(kproof_bytes).hexdigest()
        blob = webhook_mod.pack_submission_bundle(proof_bytes, kproof_bytes)
        replies = []
        handler = SimpleNamespace(
            path="/submissions/upload",
            server=SimpleNamespace(database=str(db_path), desk_secret=WEBHOOK_SECRET, submissions_dir=subs_dir),
            headers={
                "Content-Length": str(len(blob)),
                "X-Goldbach-Upload-Ticket": make_upload_ticket(WEBHOOK_SECRET, ticket),
            },
            rfile=BytesIO(blob),
            connection=SimpleNamespace(settimeout=lambda _t: None),
            respond_json=lambda status, body: replies.append((status, body)),
        )
        webhook_mod.Receiver.do_PUT(handler)
        self.assertEqual(len(replies), 1)
        return replies[0]

    def test_backlog_dedup_round_robin_reconcile_and_transitive_supersede(self):
        with tempfile.TemporaryDirectory() as folder:
            subs = Path(folder) / "submissions"
            with self._open_db() as db:
                for jid, handle, gap, mod in (
                    (101, "saladday", "L-gap-1", "Conjectures.G1"),
                    (102, "SaladDay", "L-gap-1", "Conjectures.G1"),
                    (103, "saladday", "L-gap-2", "Conjectures.G2"),
                    (104, "saladday", "L-gap-1", "Conjectures.G1"),
                    (105, "saladday", "L-gap-2", "Conjectures.G2"),
                    (106, "shihaoyang0423", "L-gap-h1", "Conjectures.H1"),
                    (107, "shihaoyang0423", "L-gap-h2", "Conjectures.H2"),
                    (108, "ranxu10", "L-gap-r1", "Conjectures.R1"),
                ):
                    self._write_bundle(db, subs, jid, handle, gap, module=mod)

                self.assertEqual(self._dispatch_ids(db, subs), [104, 106, 108, 105, 107])
                results = dict(db.execute("SELECT job_id, result FROM jenkins_dispatches").fetchall())
                for stale_id in (101, 102, 103):
                    self.assertEqual(results[stale_id], "SUPERSEDED")
                for live_id in (104, 105, 106, 107, 108):
                    self.assertIsNone(results[live_id])

                # Both 101 and 102 point transitively to final winner 104.
                self.assertEqual(
                    db.execute(
                        "SELECT old_job_id, new_job_id FROM jenkins_dispatch_superseded ORDER BY old_job_id"
                    ).fetchall(),
                    [(101, 104), (102, 104), (103, 105)],
                )

                # reconcile() ignores SUPERSEDED rows even past UNCONFIRMED_TTL.
                with db:
                    db.execute(
                        "INSERT OR REPLACE INTO jenkins_dispatch_times VALUES (101, ?)",
                        (int(time.time()) - jenkins_dispatch.UNCONFIRMED_TTL - 60,),
                    )
                reconcile_client = MagicMock()
                jenkins_dispatch.reconcile(db, reconcile_client)
                reconcile_client.get.assert_not_called()
                self.assertEqual(
                    db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=101").fetchone()[0],
                    "SUPERSEDED",
                )

                # Already-claimed job skipped silently without logging 'Superseded pending job'.
                with self.assertNoLogs(level="INFO"):
                    with db:
                        jenkins_dispatch._write_superseded_records(
                            db, [(make_job(104, "user:saladday", "L-gap-1"), make_job(199, "user:saladday", "L-gap-1"))],
                        )
                self.assertIsNone(
                    db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=104").fetchone()[0]
                )

    def test_target_scoping_distinct_kinds_modules_prs_and_admission_filters(self):
        with tempfile.TemporaryDirectory() as folder:
            subs = Path(folder) / "submissions"
            # 1) Distinct prove/refute/cut & modules under the same (user, gap) stay independent.
            with self._open_db() as db:
                self._write_bundle(db, subs, 1, "alice", "L-demo", task_kind="prove", module="Mod.Prove")
                self._write_bundle(db, subs, 2, "alice", "L-demo", task_kind="refute", module="Mod.Refute")
                self._write_bundle(db, subs, 3, "alice", "L-demo", task_kind="cut", module="Mod.Cut")
                self._write_bundle(db, subs, 4, "alice", "L-demo", task_kind="prove", module="Mod.Prove")
                self.assertEqual(self._dispatch_ids(db, subs), [4, 2, 3])
                self.assertEqual(
                    db.execute("SELECT job_id FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchall(),
                    [(1,)],
                )

            # 2) Distinct PRs for same (user, gap) never supersede each other; legacy deliveries fallback works.
            with self._open_db() as db:
                db.execute("CREATE TABLE deliveries (id TEXT PRIMARY KEY, event TEXT NOT NULL, body BLOB NOT NULL)")
                for jid, pr, login in ((1, 501, "alice"), (2, 502, "alice"), (3, 501, "alice"), (4, 503, "bob")):
                    payload = {
                        "issue": {"number": pr, "user": {"login": login}},
                        "comment": {"id": 9000 + jid, "user": {"login": login}, "body": "/goldbach-check L-same"},
                    }
                    with db:
                        db.execute("INSERT INTO deliveries VALUES (?, 'issue_comment', ?)", (f"d-{jid}", json.dumps(payload).encode()))
                        db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, ?, ?, ?)",
                                   (jid, f"{jid:040x}", pr, str(9000 + jid), f"d-{jid}"))
                self.assertEqual(self._dispatch_ids(db, jobs=AUTH_PR_JOBS), [3, 4, 2])
                self.assertEqual(
                    db.execute("SELECT job_id FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchall(),
                    [(1,)],
                )

            # 3) poll_desk synthetic enqueue_delivery persists metadata for per-user round-robin without deliveries rows.
            with self._open_db() as db:
                for pr, cid, handle, gap in ((501, 701, "alice", "L-a1"), (502, 702, "alice", "L-a2"), (503, 703, "bob", "L-b1")):
                    head = f"{pr:040x}"
                    user = {"login": handle, "type": "User"}
                    event = {
                        "action": "created",
                        "issue": {"number": pr, "pull_request": True, "user": user},
                        "comment": {"id": cid, "user": user, "body": f"/goldbach-check {gap}"},
                    }
                    self.assertEqual(event_jobs.enqueue_delivery(db, f"desk:{cid}:{head}", "issue_comment", event, (), comment_head=head), 1)
                prs = []
                client = MagicMock()
                client.enqueue.side_effect = lambda name, params: prs.append(params["CI_PR"]) or 1
                jenkins_dispatch.dispatch(db, client, AUTH_PR_JOBS)
                self.assertEqual(prs, [501, 503, 502])

            # 4) Admission filters (first_formal_job_id, formal_canary_pr) run BEFORE deduplication.
            with self._open_db() as db:
                with db:
                    for jid, pr, sha in ((1, 501, "1" * 40), (2, 501, "1" * 40), (3, 502, "3" * 40)):
                        db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, ?, ?, ?)", (jid, sha, pr, str(100 + jid), f"d{jid}"))
                        event_jobs.record_job_metadata(db, jid, handle="alice", gap="L-gap-1")
                with patch.object(dispatch_cycle, "process"), patch.object(jenkins_dispatch, "reconcile"), patch.object(jenkins_dispatch, "collect"):
                    dispatch_cycle.cycle(db, None, MagicMock(enqueue=MagicMock(return_value=1)), AUTH_PR_JOBS, first_formal_job_id=3, formal_canary_pr=501)
                    self.assertEqual(db.execute("SELECT job_id, result FROM jenkins_dispatches").fetchall(), [])
                    enq = []
                    cl2 = MagicMock()
                    cl2.enqueue.side_effect = lambda name, params: enq.append(params["CI_JOB_ID"]) or 1
                    dispatch_cycle.cycle(db, None, cl2, AUTH_PR_JOBS, first_formal_job_id=1, formal_canary_pr=501)
                self.assertEqual(enq, [2])
                rows = dict(db.execute("SELECT job_id, result FROM jenkins_dispatches").fetchall())
                self.assertEqual(rows[1], "SUPERSEDED")
                self.assertNotIn(3, rows)

    def test_cross_cycle_fairness_slot_contention_crash_and_http_refusals(self):
        with tempfile.TemporaryDirectory() as folder:
            subs = Path(folder) / "submissions"

            # 1) Cross-cycle round-robin under 1-slot contention.
            with self._open_db() as db:
                self._fill_slots(db, slow=8)
                for jid, handle, gap, mod in (
                    (201, "alice", "L-a1", "Mod.A1"), (202, "alice", "L-a2", "Mod.A2"),
                    (203, "bob", "L-b1", "Mod.B1"), (204, "carol", "L-c1", "Mod.C1"), (205, "carol", "L-c2", "Mod.C2"),
                ):
                    self._write_bundle(db, subs, jid, handle, gap, module=mod)
                dispatched = []
                for step in range(5):
                    if step > 0:
                        with db:
                            db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=?", (step,))
                    dispatched.extend(self._dispatch_ids(db, subs))
                self.assertEqual(dispatched, [201, 203, 204, 202, 205])

            # 2) Full-slot in-place replacement preserves problem order [X#12, Y#11] across cycles.
            with self._open_db() as db:
                self._fill_slots(db, slow=9)
                self._write_bundle(db, subs, 10, "alice", "L-x", module="Mod.X")
                self._write_bundle(db, subs, 11, "alice", "L-y", module="Mod.Y")
                self._write_bundle(db, subs, 12, "alice", "L-x", module="Mod.X")
                self.assertEqual(self._dispatch_ids(db, subs), [])
                self.assertEqual(db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=10").fetchone()[0], "SUPERSEDED")
                out = []
                for freed in (1, 2):
                    with db:
                        db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=?", (freed,))
                    out.extend(self._dispatch_ids(db, subs))
                self.assertEqual(out, [12, 11])

            # 3) Mid-cycle crash persists user rotation ([12, 11]) AND fast-lane crash preserves slow order ([12, 11]).
            with self._open_db() as db:
                self._write_bundle(db, subs, 10, "alice", "L-a1", module="Mod.A1")
                self._write_bundle(db, subs, 11, "alice", "L-a2", module="Mod.A2")
                self._write_bundle(db, subs, 12, "bob", "L-b1", module="Mod.B1")
                with self.assertRaises(SystemExit):
                    self._dispatch_ids(db, subs, hook=lambda n, p: (_ for _ in ()).throw(SystemExit("crash")) if p["CI_JOB_ID"] == 10 else None)
                self.assertEqual(self._dispatch_ids(db, subs), [12, 11])

            with self._open_db() as db:
                self._write_bundle(db, subs, 10, "alice", "L-x", lane="slow", module="Mod.X")
                self._write_bundle(db, subs, 11, "alice", "L-y", lane="slow", module="Mod.Y")
                self._write_bundle(db, subs, 12, "alice", "L-x", lane="slow", module="Mod.X")
                self._write_bundle(db, subs, 13, "bob", "L-f", lane="fast", module="Mod.F")
                with self.assertRaises(SystemExit):
                    self._dispatch_ids(db, subs, hook=lambda n, p: (_ for _ in ()).throw(SystemExit("fast crash")) if p["CI_JOB_ID"] == 13 else None)
                self.assertEqual(self._dispatch_ids(db, subs), [12, 11])

            # 4) HTTP 400 refusal preserves user turn both on first attempt and after an earlier success in the same cycle.
            for busy_slow, bundles, fail_id, expected_c1, expected_c2 in (
                (
                    8,
                    [(9, "alice", "L-a1", "Mod.A1"), (10, "bob", "L-b1", "Mod.B1"), (11, "bob", "L-b2", "Mod.B2")],
                    9, [9, 10], [9],
                ),
                (
                    6,
                    [(10, "alice", "L-a1", "Mod.A1"), (11, "alice", "L-a2", "Mod.A2"),
                     (12, "bob", "L-b1", "Mod.B1"), (13, "bob", "L-b2", "Mod.B2"), (14, "bob", "L-b3", "Mod.B3")],
                    11, [10, 12, 11, 13], [11],
                ),
            ):
                with self._open_db() as db:
                    self._fill_slots(db, slow=busy_slow)
                    for jid, handle, gap, mod in bundles:
                        self._write_bundle(db, subs, jid, handle, gap, module=mod)
                    def fail_400(_n, params, target=fail_id):
                        if params["CI_JOB_ID"] == target:
                            raise HTTPError("http://jenkins/build", 400, "Bad Request", {}, BytesIO(b""))
                    with self.assertLogs(level="WARNING"):
                        self.assertEqual(self._dispatch_ids(db, subs, hook=fail_400), expected_c1)
                    with db:
                        db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=1")
                    self.assertEqual(self._dispatch_ids(db, subs), expected_c2)

    def test_cross_lane_dedup_arrival_preservation_and_concurrent_claims(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subs = root / "submissions"

            # 1) Same-cycle slow->fast dedup & earliest-arrival slot preservation.
            with self._open_db() as db:
                self._write_bundle(db, subs, 1, "alice", "L-x", lane="slow", module="Mod.X")
                self._write_bundle(db, subs, 2, "alice", "L-y", lane="fast", module="Mod.Y")
                self._write_bundle(db, subs, 3, "alice", "L-x", lane="fast", module="Mod.X")
                self._write_bundle(db, subs, 4, "bob", "L-b", lane="slow", module="Mod.B")
                self.assertEqual(self._dispatch_ids(db, subs), [3, 2, 4])
                self.assertEqual(db.execute("SELECT job_id FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchall(), [(1,)])

            # 2) Multi-round cross-lane switch (including shared fast Y#22 and 3-round slow->slow->fast) preserves arrival slot.
            for shared_y, extra_slow in ((False, False), (True, False), (True, True)):
                with self._open_db() as db:
                    self._fill_slots(db, fast=4, slow=9)
                    self._write_bundle(db, subs, 21, "alice", "L-x", lane="slow", module="Mod.X")
                    self._write_bundle(db, subs, 22, "alice", "L-y", lane="fast", module="Mod.Y", shared_in_ticket=shared_y)
                    self.assertEqual(self._dispatch_ids(db, subs), [])
                    final_id = 23
                    if extra_slow:
                        self._write_bundle(db, subs, 23, "alice", "L-x", lane="slow", module="Mod.X")
                        self.assertEqual(self._dispatch_ids(db, subs), [])
                        final_id = 24
                    self._write_bundle(db, subs, final_id, "alice", "L-x", lane="fast", module="Mod.X")
                    with db:
                        db.execute("UPDATE jenkins_dispatches SET result='SUCCESS' WHERE job_id=1")
                    self.assertEqual(self._dispatch_ids(db, subs), [final_id])

            # 3) Concurrent fast arrival before slow claim (both unclaimed and already-claimed) supersedes slow #1.
            for pre_claimed in (False, True):
                db_path = root / f"conc_{int(pre_claimed)}.db"
                with self._open_db(db_path) as db, closing(sqlite3.connect(str(db_path), timeout=15)) as db2:
                    self._write_bundle(db, subs, 1, "alice", "L-race", lane="slow", module="Mod.Race")
                    injected = False

                    def inject_fast(job_id, kind, sha, pr, name):
                        nonlocal injected
                        if job_id == 1 and not injected:
                            injected = True
                            self._write_bundle(db2, subs, 2, "alice", "L-race", lane="fast", module="Mod.Race")
                            if pre_claimed:
                                with db2:
                                    db2.execute("INSERT INTO jenkins_dispatches VALUES (2, 'goldbach-formal-isolated', 202, NULL, NULL)")
                        return True

                    self.assertEqual(self._dispatch_ids(db, subs, prepare=inject_fast), [])
                    self.assertEqual(db.execute("SELECT result FROM jenkins_dispatches WHERE job_id=1").fetchone()[0], "SUPERSEDED")
                    self.assertEqual(self._dispatch_ids(db, subs), [] if pre_claimed else [2])

    def test_fifo_rollback_and_zero_ticket_io_fast_path(self):
        with tempfile.TemporaryDirectory() as folder:
            subs = Path(folder) / "submissions"
            # 1) FIFO keeps mixed tier-0 order, clears stale RR snapshots, and lets RR restart clean.
            with self._open_db() as db:
                with db:
                    db.execute("INSERT INTO jenkins_dispatch_queue_state VALUES ('slow_bundle', ?)",
                               (json.dumps({"user_order": ["user:bob", "user:alice"]}),))
                    db.execute("INSERT INTO ci_jobs VALUES (1, 'site', ?, 0, '', 'push:1')", ("1" * 40,))
                    db.execute("INSERT INTO ci_jobs VALUES (2, 'authoritative', ?, 501, '901', 'pr:1')", ("2" * 40,))
                    db.execute("INSERT INTO ci_jobs VALUES (3, 'advisory', ?, 502, '', 'pr:2')", ("3" * 40,))
                order = []
                client = MagicMock()
                client.enqueue.side_effect = lambda name, params: order.append((name, params["CI_JOB_ID"])) or 1
                with patch.dict(os.environ, {"GOLDBACH_DISPATCH_QUEUE_POLICY": "fifo"}):
                    jenkins_dispatch.dispatch(
                        db, client,
                        {"site": "goldbach-site-revision", "authoritative-pr": "goldbach-formal-isolated", "advisory-pr": "goldbach-proof-isolated"},
                        submissions_dir=subs,
                    )
                self.assertEqual(order, [("goldbach-site-revision", 1), ("goldbach-formal-isolated", 2), ("goldbach-proof-isolated", 3)])
                self.assertEqual(db.execute("SELECT count(*) FROM jenkins_dispatch_queue_state").fetchone()[0], 0)
                self._write_bundle(db, subs, 12, "alice", "L-a", module="Mod.A")
                self._write_bundle(db, subs, 13, "bob", "L-b", module="Mod.B")
                self.assertEqual(self._dispatch_ids(db, subs), [12, 13])

            # 2) Complete ci_job_metadata (shared=0) performs 0 ticket.json reads on a 200-job backlog.
            io_subs = Path(folder) / "io_subs"
            with self._open_db() as db_io:
                for i in range(1, 201):
                    self._write_bundle(db_io, io_subs, i, "alice", f"L-io-{i}", module=f"Mod.IO{i}")
                with db_io:
                    db_io.execute("UPDATE ci_job_metadata SET shared=0")
                reads = [0, 0]
                raw_read_text = Path.read_text

                def count_reads(path_obj, *args, **kwargs):
                    if path_obj.name == "ticket.json":
                        reads[1 if db_io.in_transaction else 0] += 1
                    return raw_read_text(path_obj, *args, **kwargs)

                with patch.object(Path, "read_text", autospec=True, side_effect=count_reads):
                    dispatched = self._dispatch_ids(db_io, io_subs)
                self.assertEqual(len(dispatched), 9)
                self.assertEqual(reads, [0, 0])

    def test_shared_rewards_and_fail_closed_ticket_metadata_fallback(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subs = root / "submissions"

            # 1) Shared only in ticket.json or only in reward_intake never supersede.
            with self._open_db() as db:
                self._write_bundle(db, subs, 301, "alice", "L-st", module="Mod.ST", shared_in_ticket=True)
                self._write_bundle(db, subs, 302, "alice", "L-st", module="Mod.ST", shared_in_ticket=True)
                self._write_bundle(db, subs, 303, "bob", "L-sd", module="Mod.SD", shared_in_db=True)
                self._write_bundle(db, subs, 304, "bob", "L-sd", module="Mod.SD", shared_in_db=True)
                self.assertEqual(self._dispatch_ids(db, subs), [301, 303, 302, 304])
                self.assertEqual(db.execute("SELECT count(*) FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchone()[0], 0)

            # 2) Legacy incomplete target, invalid/mismatched ticket.json, or ticket read OSError/PermissionError fail closed.
            for case in ("missing_stmt", "empty_ticket", "wrong_id", "read_oserror", "whitespace_stmt"):
                with self._open_db() as db:
                    stmt2 = "2" * 64 if case == "whitespace_stmt" else ("" if case == "missing_stmt" else "a" * 64)
                    stmt1 = "1" * 64 if case == "whitespace_stmt" else stmt2
                    s1 = self._write_bundle(db, subs, 11, "alice", f"L-{case}", module="Mod.FC", statement_sha256=stmt1, shared_in_ticket=(case == "read_oserror"))
                    self._write_bundle(db, subs, 12, "alice", f"L-{case}", module="Mod.FC", statement_sha256=stmt2)
                    if case == "empty_ticket":
                        (subs / s1 / "ticket.json").write_text("{}", encoding="utf-8")
                    elif case == "wrong_id":
                        (subs / s1 / "ticket.json").write_text(
                            json.dumps({"submission_id": "f" * 40, "handle": "alice", "gap": f"L-{case}", "shared_rewards": False}),
                            encoding="utf-8",
                        )
                    elif case == "whitespace_stmt":
                        with db:
                            db.execute("UPDATE ci_job_metadata SET statement_sha256='   ', shared=0")
                    orig_read = Path.read_text

                    def flaky_read(path_obj, *args, **kwargs):
                        if case == "read_oserror" and path_obj.parent.name == s1 and path_obj.name == "ticket.json":
                            raise PermissionError("no access")
                        return orig_read(path_obj, *args, **kwargs)

                    with patch.object(Path, "read_text", autospec=True, side_effect=flaky_read):
                        self.assertEqual(self._dispatch_ids(db, subs), [11, 12], case)
                    self.assertEqual(db.execute("SELECT count(*) FROM jenkins_dispatches WHERE result='SUPERSEDED'").fetchone()[0], 0, case)

            # 3) Concurrent candidate with empty or whitespace-only legacy metadata handle/gap still falls back to ticket.json.
            for raw_handle, raw_gap in (("", ""), ("   ", "  ")):
                db_path = root / f"ws_{len(raw_handle)}.db"
                with self._open_db(db_path) as db1, closing(sqlite3.connect(str(db_path), timeout=15)) as db2:
                    self._write_bundle(db1, subs, 1, "alice", "L-ws", lane="slow", module="Mod.WS")
                    injected = False

                    def inject_meta(job_id, kind, sha, pr, name):
                        nonlocal injected
                        if job_id == 1 and not injected:
                            injected = True
                            self._write_bundle(db2, subs, 2, "alice", "L-ws", lane="fast", module="Mod.WS", write_metadata=False)
                            with db2:
                                db2.execute("INSERT INTO ci_job_metadata (job_id, handle, gap) VALUES (2, ?, ?)", (raw_handle, raw_gap))
                        return True

                    self.assertEqual(self._dispatch_ids(db1, subs, prepare=inject_meta), [])
                    self.assertEqual(db1.execute("SELECT result FROM jenkins_dispatches WHERE job_id=1").fetchone()[0], "SUPERSEDED")

    def test_desk_supersede_endpoint_and_outbox_settlement(self):
        future_now = time.time() + 25 * 3600
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subs = root / "submissions"
            desk = self._make_desk(root / "desk.db", "L-demo", "Conjectures.Goldbach.Demo")
            now = int(time.time())

            # 1) End-to-end real Desk lease release + 24h retention before GC pruning.
            with self._open_db(outbox=True, archive=True) as db:
                old_sha = self._write_bundle(db, subs, 501, "alice", "L-demo", module="Conjectures.Goldbach.Demo")
                new_sha = self._write_bundle(db, subs, 502, "alice", "L-demo", module="Conjectures.Goldbach.Demo")
                tok = "a" * 43
                self._insert_lease(desk, tok, "L-demo", "alice", 0, old_sha, now=now)
                self._dispatch_ids(db, subs)

                def route_to_desk(_url, sec, *, pr, gap, head, handle, superseded_head,
                                  diagnostic=None, task_kind="", module="", statement_sha256=""):
                    body = {"pr": pr, "gap": gap, "head": head, "handle": handle,
                            "superseded_head": superseded_head, "diagnostic": diagnostic,
                            "kind": task_kind, "module": module, "statement_sha256": statement_sha256}
                    st, reply = self._desk_supersede(desk, body, secret=sec)
                    self.assertEqual(st, 200)
                    return reply

                with patch.object(desk_outbox, "report_superseded", side_effect=route_to_desk):
                    desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", TEST_SECRET)
                _, lease = desk.lease_status(f"Bearer {tok}", now)
                self.assertEqual((lease["state"], lease["release_reason"], lease["superseded_head"]), ("released", "superseded", new_sha))
                self.assertEqual(desk_outbox.prune_stale_submissions(db, subs, now=time.time()), 0)
                self.assertTrue((subs / old_sha).is_dir())
                self.assertEqual(desk_outbox.prune_stale_submissions(db, subs, now=future_now), 1)
                self.assertFalse((subs / old_sha).exists())
                self.assertTrue((subs / new_sha).is_dir())
                self.assertEqual(db.execute("SELECT count(*) FROM failure_archive_queue").fetchone()[0], 0)
                self.assertEqual(db.execute("SELECT count(*) FROM desk_outbox").fetchone()[0], 0)

            # 2) PR A->B->A never calls /api/desk/supersede; target fields scope Desk release; strict pr==0 & required fields.
            with self._open_db(outbox=True) as db:
                head_a, head_b = "a" * 40, "b" * 40
                with db:
                    for jid, sha in ((1, head_a), (2, head_b), (3, head_a)):
                        db.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 501, ?, ?)", (jid, sha, str(900 + jid), f"d{jid}"))
                        event_jobs.record_job_metadata(db, jid, handle="alice", gap="L-demo")
                tok_a = "b" * 43
                self._insert_lease(desk, tok_a, "L-demo", "alice", 501, head_a, now=now)
                self.assertEqual(self._dispatch_ids(db, jobs=AUTH_PR_JOBS), [3])
                with patch.object(desk_outbox, "report_superseded") as sup_mock:
                    desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", TEST_SECRET)
                sup_mock.assert_not_called()
                self.assertEqual(desk.lease_status(f"Bearer {tok_a}", now)[1]["state"], "submitted")

            tok_p, tok_r, tok_leg = "p" * 43, "r" * 43, "l" * 43
            head_x, head_y, head_leg = "c" * 40, "d" * 40, "e" * 40
            self._insert_lease(desk, tok_p, "L-demo", "alice", 0, head_x, kind="prove", module="Mod.P", statement_sha256="2" * 64, now=now)
            self._insert_lease(desk, tok_r, "L-demo", "alice", 0, head_x, kind="refute", module="Mod.R", statement_sha256="3" * 64, now=now)
            self._insert_lease(desk, tok_leg, "L-demo", "alice", 0, head_leg, kind="prove", module=None, statement_sha256="4" * 64, run_id=777, now=now)

            st, reply = self._desk_supersede(desk, {
                "pr": 0, "gap": "L-demo", "head": head_x, "handle": "alice", "superseded_head": head_y,
                "kind": "prove", "module": "Mod.P", "statement_sha256": "2" * 64,
            })
            self.assertEqual((st, reply["released"], reply["protected"]), (200, 1, False))
            self.assertEqual(desk.lease_status(f"Bearer {tok_p}", now)[1]["state"], "released")
            self.assertEqual(desk.lease_status(f"Bearer {tok_r}", now)[1]["state"], "submitted")

            st_leg, leg_reply = self._desk_supersede(desk, {
                "pr": 0, "gap": "L-demo", "head": head_leg, "handle": "alice", "superseded_head": head_y,
                "kind": "prove", "module": "Conjectures.Goldbach.Demo", "statement_sha256": "4" * 64,
            })
            self.assertEqual((st_leg, leg_reply["released"], leg_reply["protected"]), (200, 0, True))

            for bad_body in (
                {"pr": 501, "gap": "L-demo", "head": "1" * 40, "handle": "alice", "superseded_head": "2" * 40,
                 "kind": "prove", "module": "Mod.P", "statement_sha256": "a" * 64},
                {"pr": -1, "gap": "L-demo", "head": "1" * 40, "handle": "alice", "superseded_head": "2" * 40,
                 "kind": "prove", "module": "Mod.P", "statement_sha256": "a" * 64},
                {"pr": False, "gap": "L-demo", "head": "1" * 40, "handle": "alice", "superseded_head": "2" * 40,
                 "kind": "prove", "module": "Mod.P", "statement_sha256": "a" * 64},
                {"pr": 0.0, "gap": "L-demo", "head": "1" * 40, "handle": "alice", "superseded_head": "2" * 40,
                 "kind": "prove", "module": "Mod.P", "statement_sha256": "a" * 64},
                {"pr": 0, "gap": "L-demo", "head": "1" * 40, "handle": "alice", "superseded_head": "2" * 40},
            ):
                self.assertEqual(self._desk_supersede(desk, bad_body)[0], 400)

            # 3) Outbox retry semantics: HTTP 404 diagnostic once, non-stored/protected fail-closed, UnicodeDecodeError isolation.
            with self._open_db(outbox=True) as db:
                h1 = self._write_bundle(db, subs, 601, "alice", "L-o", module="Mod.O")
                h2 = self._write_bundle(db, subs, 602, "bob", "L-o", module="Mod.O")
                self._mark_superseded(db, 601, h1, gap="L-o", module="Mod.O")
                self._mark_superseded(db, 602, h2, handle="bob", gap="L-o", module="Mod.O")

                with patch.object(
                    desk_outbox, "report_superseded",
                    side_effect=HTTPError("https://desk/api/desk/supersede", 404, "Not Found", {}, BytesIO(b"")),
                ), patch.object(desk_outbox, "report_diagnostic", return_value={"stored": True}) as diag_mock:
                    desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", TEST_SECRET)
                self.assertEqual(diag_mock.call_count, 2)
                self.assertEqual(
                    db.execute("SELECT notified, protected, diag_sent FROM jenkins_dispatch_superseded WHERE old_job_id=601").fetchone(),
                    (0, 1, 1),
                )

                # Row 601 hits UnicodeDecodeError -> backs off without aborting row 602.
                with db:
                    db.execute("UPDATE jenkins_dispatch_superseded SET retry_at=0")

                def flaky_utf8(_url, _sec, **kw):
                    if kw["head"] == h1:
                        raise UnicodeDecodeError("utf-8", b"\xff", 0, 1, "bad byte")
                    return {"stored": True, "released": 1, "protected": False}

                with patch.object(desk_outbox, "report_superseded", side_effect=flaky_utf8):
                    desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", TEST_SECRET)
                self.assertEqual(
                    db.execute("SELECT old_job_id, notified, protected, error FROM jenkins_dispatch_superseded ORDER BY old_job_id").fetchall(),
                    [(601, 0, 1, "UnicodeDecodeError"), (602, 1, 0, None)],
                )

                # Fail-closed on stored=False, missing protected, protected=None, protected=True.
                for reply, expected in (
                    ({"stored": False, "protected": False}, (0, 1)),
                    ({"stored": True, "released": 0}, (1, 1)),
                    ({"stored": True, "protected": None}, (1, 1)),
                    ({"stored": True, "protected": True}, (1, 1)),
                ):
                    with db:
                        db.execute("UPDATE jenkins_dispatch_superseded SET notified=0, protected=1, retry_at=0 WHERE old_job_id=601")
                    with patch.object(desk_outbox, "report_superseded", return_value=reply):
                        desk_outbox.reconcile_superseded(db, "https://desk.example/api/verdict", TEST_SECRET)
                    self.assertEqual(
                        db.execute("SELECT notified, protected FROM jenkins_dispatch_superseded WHERE old_job_id=601").fetchone(),
                        expected,
                    )

    def test_age_based_gc_safety_guards_and_failure_archive(self):
        future_now = time.time() + 25 * 3600
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            subs = root / "submissions"
            with self._open_db(root / "gc.db", outbox=True, archive=True) as db:
                db.execute("CREATE TABLE proof_merges (job_id INTEGER PRIMARY KEY, state TEXT NOT NULL)")

                # Build candidates that must ALL be preserved by GC for distinct reasons:
                h_no_row = self._write_bundle(db, subs, 1, "alice", "L-g", module="Mod.G")
                self._mark_superseded(db, 1, h_no_row, with_outbox_row=False)

                h_default_prot = self._write_bundle(db, subs, 2, "alice", "L-g", module="Mod.G")
                self._mark_superseded(db, 2, h_default_prot, notified=1, protected=1)

                h_meta_sh = self._write_bundle(db, subs, 3, "alice", "L-s", module="Mod.S")
                h_tick_sh = self._write_bundle(db, subs, 4, "alice", "L-s", module="Mod.S", shared_in_ticket=True)
                h_db_sh = self._write_bundle(db, subs, 5, "alice", "L-s", module="Mod.S", shared_in_db=True)
                h_merge = self._write_bundle(db, subs, 6, "alice", "L-s", module="Mod.S")
                h_noticket = self._write_bundle(db, subs, 7, "alice", "L-s", module="Mod.S")
                h_arch = self._write_bundle(db, subs, 8, "alice", "L-s", module="Mod.S")
                for jid, h in ((3, h_meta_sh), (4, h_tick_sh), (5, h_db_sh), (6, h_merge), (7, h_noticket), (8, h_arch)):
                    self._mark_superseded(db, jid, h, notified=1, protected=0)
                with db:
                    db.execute("UPDATE ci_job_metadata SET shared=1 WHERE job_id=3")
                    db.execute("INSERT INTO proof_merges VALUES (6, 'retry')")
                    db.execute("INSERT INTO failure_archive_queue VALUES (8, 100, 0)")
                (subs / h_noticket / "ticket.json").unlink()

                # Missing root & open BEGIN DEFERRED transaction both fail closed (0 deleted).
                self.assertEqual(desk_outbox.prune_stale_submissions(db, root / "missing-root", now=future_now), 0)
                self.assertEqual(desk_outbox.prune_stale_submissions(db, subs, now=future_now), 0)

                # Unblock h_arch, verify open DEFERRED tx and rename PermissionError still protect it, then prune cleanly.
                with db:
                    db.execute("UPDATE failure_archive_queue SET done=1 WHERE job_id=8")
                db.execute("BEGIN DEFERRED")
                db.execute("SELECT 1 FROM ci_jobs LIMIT 1").fetchone()
                self.assertEqual(desk_outbox.prune_stale_submissions(db, subs, now=future_now), 0)
                db.rollback()
                with patch.object(Path, "rename", side_effect=PermissionError("read-only")):
                    self.assertEqual(desk_outbox.prune_stale_submissions(db, subs, now=future_now), 0)
                self.assertEqual(desk_outbox.prune_stale_submissions(db, subs, now=future_now), 1)
                self.assertFalse((subs / h_arch).exists())
                for kept in (h_no_row, h_default_prot, h_meta_sh, h_tick_sh, h_db_sh, h_merge, h_noticket):
                    self.assertTrue((subs / kept).is_dir())

            # failure_archive.reconcile converges stray SUPERSEDED without run, preserves run_id=7777 and run_id=0.
            arc_root = root / "failures"
            arc_root.mkdir(mode=0o700)
            (arc_root / ".pending").mkdir(mode=0o700)
            with self._open_db(outbox=True, archive=True) as db_a:
                for jid, run_id in ((901, None), (902, 7777), (903, 0)):
                    sha = f"{jid:040x}"
                    with db_a:
                        db_a.execute("INSERT INTO ci_jobs VALUES (?, 'authoritative', ?, 0, ?, 'u')", (jid, sha, f"bundle:slow:{sha}"))
                        db_a.execute("INSERT INTO jenkins_dispatches VALUES (?, 'ci', NULL, NULL, 'SUPERSEDED')", (jid,))
                        if run_id is not None:
                            db_a.execute("INSERT INTO desk_runs VALUES (?, ?)", (jid, run_id))
                        db_a.execute("INSERT INTO failure_archive_queue VALUES (?, 1700000000, 0)", (jid,))
                    pdir = arc_root / ".pending" / str(jid)
                    pdir.mkdir(mode=0o700)
                    (pdir / "context.json").write_text("{}", encoding="utf-8")
                with patch.dict(os.environ, {"GOLDBACH_FAILURE_ARCHIVE": str(arc_root)}):
                    failure_archive.reconcile(db_a, subs)
                self.assertEqual(
                    db_a.execute("SELECT job_id, done FROM failure_archive_queue ORDER BY job_id").fetchall(),
                    [(901, 1), (902, 0), (903, 0)],
                )
                self.assertFalse((arc_root / ".pending" / "901").exists())
                self.assertTrue((arc_root / ".pending" / "902").exists())
                self.assertTrue((arc_root / ".pending" / "903").exists())

    def test_monotonic_superseded_trigger_and_webhook_409_retention_lifecycle(self):
        from test_private_pipeline import receive_webhook as webhook_mod

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            proof_bytes = b"example : True := trivial\n"
            kproof_bytes = b"KPRF\x01\x00\x01\x02\x03"

            # 1) Monotonic SQLite trigger blocks concurrent ci_jobs resurrection during reconcile_superseded.
            race_db = root / "race.db"
            head_a, head_b = "a" * 40, "b" * 40
            with self._open_db(race_db, outbox=True) as out_conn, closing(sqlite3.connect(str(race_db), timeout=15)) as in_conn:
                with out_conn:
                    out_conn.execute("INSERT INTO ci_jobs VALUES (1, 'authoritative', ?, 0, ?, 'u1')", (head_a, f"bundle:slow:{head_a}"))
                    out_conn.execute("INSERT INTO ci_jobs VALUES (2, 'authoritative', ?, 0, ?, 'u2')", (head_b, f"bundle:slow:{head_b}"))
                self._mark_superseded(out_conn, 1, head_a, new_job_id=2, new_head=head_b)
                active_after = []

                def try_resurrect(_url, _sec, **_kw):
                    with in_conn:
                        in_conn.execute("INSERT INTO ci_jobs VALUES (3, 'authoritative', ?, 0, ?, 'u3')", (head_a, f"bundle:fast:{head_a}"))
                    active_after.append(event_jobs.head_has_active_job(in_conn, 0, head_a))
                    return {"stored": True, "released": 1, "protected": False}

                with patch.object(desk_outbox, "report_superseded", side_effect=try_resurrect):
                    desk_outbox.reconcile_superseded(out_conn, "https://desk.example/api/verdict", TEST_SECRET)
                self.assertEqual(active_after, [False])
                self.assertEqual(in_conn.execute("SELECT id FROM ci_jobs WHERE sha=?", (head_a,)).fetchall(), [(1,)])

            # 2) Dead GC'd head retry -> 409 without recreating dir; probe_db sqlite3.Error -> 503 without promoting dir.
            wh_db, wh_subs = root / "wh.db", root / "wh_subs"
            head_dead = "7" * 40
            with self._open_db(wh_db, outbox=True) as wconn:
                self._write_bundle(wconn, wh_subs, 1, "alice", "L-il", module="Mod.IL", sha=head_dead)
                self._mark_superseded(wconn, 1, head_dead, new_job_id=2, gap="L-il", module="Mod.IL", notified=1, protected=0)

            # GC interleaved between receive-webhook's two final_dir.exists() checks -> 409 and dir stays gone.
            orig_exists = Path.exists
            checks = 0

            def interleave_gc(path_obj):
                nonlocal checks
                res = orig_exists(path_obj)
                if path_obj == (wh_subs / head_dead):
                    checks += 1
                    if checks == 1 and res:
                        with closing(sqlite3.connect(str(wh_db), timeout=15)) as gc_conn:
                            self.assertEqual(desk_outbox.prune_stale_submissions(gc_conn, wh_subs, now=time.time() + 25 * 3600), 1)
                return res

            with patch.object(Path, "exists", autospec=True, side_effect=interleave_gc):
                st, body = self._put_upload(wh_db, wh_subs, head_dead, gap="L-il", module="Mod.IL")
            self.assertEqual((st, body["accepted"], body["error"]), (409, False, "submission_superseded"))
            self.assertFalse((wh_subs / head_dead).exists())

            # Subsequent dead retry (dir already absent) -> 409 (fast lane) and 503 on transient DB lock without recreating dir.
            st2, _ = self._put_upload(wh_db, wh_subs, head_dead, kproof_bytes=kproof_bytes, gap="L-il", module="Mod.IL")
            self.assertEqual(st2, 409)
            self.assertFalse((wh_subs / head_dead).exists())
            with patch.object(webhook_mod.sqlite3, "connect", side_effect=sqlite3.OperationalError("locked")):
                st3, _ = self._put_upload(wh_db, wh_subs, head_dead, gap="L-il", module="Mod.IL")
            self.assertEqual(st3, 503)
            self.assertFalse((wh_subs / head_dead).exists())

            # 3) P1: Unsettled (notified=0, protected=1) original preserved when first upload resumes after retry+supersede.
            db1, subs1 = root / "p1.db", root / "subs1"
            orig_rename = Path.rename
            intercepted = False

            def after_first_promote(path_obj, target):
                nonlocal intercepted
                res = orig_rename(path_obj, target)
                if not intercepted and target == (subs1 / head_a):
                    intercepted = True
                    self.assertEqual(self._put_upload(db1, subs1, head_a, gap="L-p1", module="Mod.P1")[0], 202)
                    self.assertEqual(self._put_upload(db1, subs1, head_b, gap="L-p1", module="Mod.P1")[0], 202)
                    with self._open_db(db1) as dconn:
                        self._dispatch_ids(dconn, subs1)
                return res

            with patch.object(Path, "rename", autospec=True, side_effect=after_first_promote):
                st_p1, _ = self._put_upload(db1, subs1, head_a, gap="L-p1", module="Mod.P1")
            self.assertEqual(st_p1, 409)
            self.assertTrue((subs1 / head_a / "proof.lean").is_file())
            self.assertTrue((subs1 / head_a / "ticket.json").is_file())

            # 4) 24h retention (fast & slow lanes): <24h 409 retries preserve originals; after real 24h GC (pruned=1),
            # post-503 orphan is reclaimed on next 409, and partial .trash-* rmtree failure is swept on next GC.
            db2, subs2 = root / "p2.db", root / "subs2"
            head_slow, head_fast = "c" * 40, "d" * 40
            with self._open_db(db2, outbox=True) as c2:
                self._write_bundle(c2, subs2, 1, "alice", "L-p2", lane="slow", module="Mod.P2", sha=head_slow)
                self._mark_superseded(c2, 1, head_slow, new_job_id=2, gap="L-p2", module="Mod.P2", notified=1, protected=0)
                self._write_bundle(c2, subs2, 3, "alice", "L-p2", lane="fast", module="Mod.P2", sha=head_fast)
                (subs2 / head_fast / "proof.kproof").write_bytes(kproof_bytes)
                self._mark_superseded(c2, 3, head_fast, new_job_id=4, gap="L-p2", module="Mod.P2", notified=1, protected=0)
                self.assertEqual(desk_outbox.prune_stale_submissions(c2, subs2, now=time.time()), 0)
                self.assertEqual(desk_outbox.prune_stale_submissions(c2, subs2, now=time.time() + 23 * 3600), 0)

            for h, kp in ((head_slow, None), (head_fast, kproof_bytes)):
                self.assertEqual(self._put_upload(db2, subs2, h, kproof_bytes=kp, gap="L-p2", module="Mod.P2")[0], 409)
                self.assertTrue((subs2 / h / "proof.lean").is_file())
                self.assertTrue((subs2 / h / "ticket.json").is_file())
                if kp is not None:
                    self.assertTrue((subs2 / h / "proof.kproof").is_file())

            with closing(sqlite3.connect(str(db2), timeout=15)) as c2:
                self.assertEqual(desk_outbox.prune_stale_submissions(c2, subs2, now=time.time() + 25 * 3600), 2)
                self.assertEqual(
                    c2.execute("SELECT old_job_id, pruned FROM jenkins_dispatch_superseded ORDER BY old_job_id").fetchall(),
                    [(1, 1), (3, 1)],
                )
            self.assertFalse((subs2 / head_slow).exists())
            self.assertFalse((subs2 / head_fast).exists())

            # Simulate post-503 orphan after real GC -> next 409 reclaims it; partial .trash-* rmtree error swept on next GC.
            def restore_orphan(head):
                (subs2 / head).mkdir(parents=True)
                (subs2 / head / "proof.lean").write_bytes(proof_bytes)
                (subs2 / head / "ticket.json").write_text(json.dumps({"submission_id": head}), encoding="utf-8")

            restore_orphan(head_slow)
            self.assertEqual(self._put_upload(db2, subs2, head_slow, gap="L-p2", module="Mod.P2")[0], 409)
            self.assertFalse((subs2 / head_slow).exists())

            restore_orphan(head_slow)
            real_rmtree = desk_outbox.shutil.rmtree

            def fail_trash_rmtree(path_arg, *args, **kwargs):
                if Path(path_arg).name.startswith(".trash-"):
                    raise PermissionError("proof.lean busy")
                return real_rmtree(path_arg, *args, **kwargs)

            with patch.object(desk_outbox.shutil, "rmtree", side_effect=fail_trash_rmtree):
                self.assertEqual(self._put_upload(db2, subs2, head_slow, gap="L-p2", module="Mod.P2")[0], 409)
            self.assertFalse((subs2 / head_slow).exists())
            self.assertEqual(len([p for p in subs2.iterdir() if p.name.startswith(".trash-")]), 1)
            with closing(sqlite3.connect(str(db2), timeout=15)) as c2:
                desk_outbox.prune_stale_submissions(c2, subs2)
            self.assertEqual([p for p in subs2.iterdir() if p.name.startswith(".trash-")], [])


if __name__ == "__main__":
    unittest.main()
