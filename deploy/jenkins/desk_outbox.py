"""Store signed desk verdict inputs independently of proof execution."""

import argparse
import json
import logging
import os
import re
import shutil
import sqlite3
import time
from contextlib import closing
from pathlib import Path
from urllib.error import HTTPError, URLError

from desk_verdict import report_diagnostic, report_superseded, send_verdict, signed_post, verdict_payload_limit
from event_jobs import desk_run_id, ensure_superseded_table, head_has_active_job, intake_time
import failure_archive


ACTIVE_HEARTBEAT_TTL = 120
MAX_SHARED_RETRIES = 3
SUBMISSION_SHA = re.compile(r"[0-9a-f]{40}", re.ASCII)
SUPERSEDED_GC_MIN_AGE = 24 * 3600


def initialize(db):
    db.execute("""CREATE TABLE IF NOT EXISTS desk_outbox (
        run INTEGER NOT NULL, attempt INTEGER NOT NULL, payload BLOB NOT NULL,
        retries INTEGER NOT NULL DEFAULT 0, retry_at INTEGER NOT NULL DEFAULT 0,
        delivered INTEGER NOT NULL DEFAULT 0, error TEXT,
        PRIMARY KEY (run, attempt)
    )""")
    ensure_superseded_table(db)


def mark_active_job(db, job_id, *, now=None):
    timestamp = int(time.time() if now is None else now)
    with db:
        db.execute("""CREATE TABLE IF NOT EXISTS active_formal_jobs (
            job_id INTEGER PRIMARY KEY, heartbeat_at INTEGER NOT NULL
        )""")
        db.execute("DELETE FROM active_formal_jobs WHERE heartbeat_at <= ?",
                   (timestamp - ACTIVE_HEARTBEAT_TTL * 10,))
        db.execute("INSERT OR REPLACE INTO active_formal_jobs (job_id, heartbeat_at) VALUES (?, ?)",
                   (job_id, timestamp))


def clear_active_job(db, job_id):
    with db:
        if db.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='active_formal_jobs'"
        ).fetchone():
            db.execute("DELETE FROM active_formal_jobs WHERE job_id=?", (job_id,))


def enqueue(db, record):
    run, attempt = record["run_id"], record["run_attempt"]
    if (type(run) is not int or run < 1 or type(attempt) is not int or attempt < 1
            or record["verdict"] not in ("ACCEPTED", "REJECTED")):
        raise ValueError("Invalid desk verdict identity or conclusion")
    payload = json.dumps(record, sort_keys=True, separators=(",", ":")).encode()
    if len(payload) > verdict_payload_limit(record):
        raise ValueError("Desk verdict exceeds the API limit")
    with db:
        db.execute("INSERT OR IGNORE INTO desk_outbox (run, attempt, payload) VALUES (?, ?, ?)",
                   (run, attempt, payload))
        previous = db.execute("SELECT payload FROM desk_outbox WHERE run=? AND attempt=?",
                              (run, attempt)).fetchone()
        if previous[0] != payload:
            raise ValueError("The run attempt already has a different verdict")


def enqueue_runner_failures(db, since, *, now=None):
    """Reconcile finished Jenkins runs that never produced a Lean verdict."""
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    if not {"ci_jobs", "desk_runs", "jenkins_dispatches"} <= tables:
        return
    have_refusals = "proof_refusals" in tables
    refused = ("AND NOT EXISTS (SELECT 1 FROM proof_refusals f WHERE f.job_id=j.id)"
               if have_refusals else "")
    have_active = "active_formal_jobs" in tables
    cutoff = int(time.time() if now is None else now) - ACTIVE_HEARTBEAT_TTL
    not_active = ("AND NOT EXISTS (SELECT 1 FROM active_formal_jobs a WHERE a.job_id=j.id AND a.heartbeat_at>?)"
                  if have_active else "")
    not_revision_active = (
        """AND NOT EXISTS (
              SELECT 1 FROM ci_jobs j3 JOIN active_formal_jobs a3 ON a3.job_id=j3.id
              WHERE j3.kind='authoritative' AND j3.pr=j.pr AND j3.sha=j.sha AND a3.heartbeat_at>?
          )""" if have_active else ""
    )
    max_before = db.execute(
        "SELECT coalesce(max(job_id), 0) + 1 FROM desk_runs WHERE run_id<?", (since,)
    ).fetchone()[0]
    min_after = db.execute(
        "SELECT min(job_id) FROM desk_runs WHERE run_id>=?", (since,)
    ).fetchone()[0]
    min_job_id = max_before if min_after is None else min(max_before, min_after)
    unstarted_params = (min_job_id, cutoff, cutoff) if have_active else (min_job_id,)
    have_intake = "reward_intake" in tables
    shared_refused = (
        "AND NOT EXISTS (SELECT 1 FROM ci_jobs jr JOIN proof_refusals fr ON fr.job_id=jr.id "
        "WHERE jr.kind='authoritative' AND jr.pr=0 AND jr.sha=j.sha)"
        if have_refusals else ""
    )
    shared_unstarted = (
        f"OR (j.pr=0 AND EXISTS (SELECT 1 FROM reward_intake i WHERE i.shared=1 AND i.submission=j.sha) "
        f"{shared_refused} "
        f"AND NOT EXISTS (SELECT 1 FROM ci_jobs jt JOIN desk_runs rt ON rt.job_id=jt.id "
        f"JOIN desk_outbox ot ON ot.run=rt.run_id AND ot.attempt=1 "
        f"WHERE jt.kind='authoritative' AND jt.pr=0 AND jt.sha=j.sha "
        f"AND json_extract(ot.payload, '$.verdict') IN ('ACCEPTED', 'REJECTED')))"
        if have_intake else ""
    )
    unstarted = db.execute(f"""
        SELECT j.id, j.pr, j.sha FROM ci_jobs j
        JOIN jenkins_dispatches d ON d.job_id=j.id
        WHERE j.kind='authoritative' AND ((j.pr>0 AND j.id>=?) {shared_unstarted})
          AND d.result IN ('FAILURE', 'ABORTED', 'CANCELLED', 'UNSTABLE', 'NOT_BUILT')
          AND NOT EXISTS (SELECT 1 FROM desk_runs r WHERE r.job_id=j.id)
          AND (j.pr=0 OR NOT EXISTS (
              SELECT 1 FROM ci_jobs j2 JOIN desk_runs r2 ON r2.job_id=j2.id
              WHERE j2.kind='authoritative' AND j2.pr=j.pr AND j2.sha=j.sha
          ))
          {refused}
          {not_active}
          {not_revision_active}
        ORDER BY j.id DESC
    """, unstarted_params).fetchall()
    seen_revisions = set()
    for job_id, pr, sha in unstarted:
        if (pr, sha) in seen_revisions:
            continue
        seen_revisions.add((pr, sha))
        desk_run_id(db, job_id)
    row_params = (since, cutoff) if have_active else (since,)
    shared_started = (
        f"OR (j.pr=0 AND EXISTS (SELECT 1 FROM reward_intake i WHERE i.shared=1 AND i.submission=j.sha) "
        f"{shared_refused})"
        if have_intake else ""
    )
    # Private bundles use PR 0. Their registered run identifies the submission at the desk.
    rows = db.execute(f"""
        SELECT j.pr, j.sha, r.run_id FROM ci_jobs j
        JOIN desk_runs r ON r.job_id=j.id
        JOIN jenkins_dispatches d ON d.job_id=j.id
        WHERE j.kind='authoritative' AND j.pr>=0 AND (r.run_id>=? {shared_started})
          AND d.result IN ('FAILURE', 'ABORTED', 'CANCELLED', 'UNSTABLE', 'NOT_BUILT')
          AND NOT EXISTS (SELECT 1 FROM desk_outbox o WHERE o.run=r.run_id AND o.attempt=1)
          {refused}
          {not_active}
    """, row_params).fetchall()
    with db:
        for pr, sha, run in rows:
            payload = json.dumps({"pr": pr, "head_sha": sha, "run_id": run, "run_attempt": 1,
                                  "verdict": "ERROR"}, sort_keys=True, separators=(",", ":")).encode()
            db.execute("INSERT OR IGNORE INTO desk_outbox (run, attempt, payload) VALUES (?, 1, ?)",
                       (run, payload))


def drain(db, url, secret):
    now = int(time.time())
    rows = db.execute("""SELECT run,attempt,payload,retries FROM desk_outbox
                         WHERE delivered=0 AND retry_at<=? ORDER BY run,attempt LIMIT 20""", (now,))
    for run, attempt, payload, retries in rows.fetchall():
        try:
            record = json.loads(payload)
            if record["verdict"] == "ERROR":
                failure_url = url.removesuffix("/api/verdict") + "/api/desk/check-failed"
                signed_post(failure_url, secret, payload, {"status": "stored"})
            else:
                intake_now = None
                if (record["verdict"] == "ACCEPTED" and record.get("head_sha")
                        and db.execute("SELECT 1 FROM sqlite_master WHERE name='reward_intake'").fetchone()
                        and db.execute("SELECT 1 FROM reward_intake WHERE submission=? AND shared=1",
                                       (record["head_sha"],)).fetchone()):
                    with db:
                        intake_now = intake_time(db)
                send_verdict(url, secret, payload, intake_now=intake_now)
        except HTTPError as error:
            retry_after = error.headers.get("Retry-After", "")
            delay = min(3600, 30 * 2 ** min(retries, 7))
            if retry_after.isdecimal():
                delay = max(delay, int(retry_after))
            message = f"HTTP {error.code}"
        except (URLError, TimeoutError, RuntimeError, json.JSONDecodeError) as error:
            delay = min(3600, 30 * 2 ** min(retries, 7))
            message = type(error).__name__
        else:
            with db:
                # After the desk records the failed run, retry the same durable upload with a new run ID,
                # up to MAX_SHARED_RETRIES times, then mark refused so the reward pool cannot deadlock.
                if json.loads(payload)["verdict"] == "ERROR" and db.execute(
                        "SELECT 1 FROM sqlite_master WHERE name='reward_intake'").fetchone():
                    row = db.execute("""SELECT j.id, j.kind, j.sha, j.source_delivery
                        FROM ci_jobs j JOIN desk_runs r ON r.job_id=j.id
                        JOIN reward_intake i ON i.submission=j.sha AND i.shared=1
                        WHERE r.run_id=? AND j.pr=0""", (run,)).fetchone()
                    if row is not None:
                        job_id, kind, sha, delivery = row
                        retry_trigger = f"bundle:slow:{sha}:retry:{job_id}"
                        already_queued = db.execute(
                            "SELECT 1 FROM ci_jobs WHERE kind=? AND sha=? AND pr=0 AND trigger=?",
                            (kind, sha, retry_trigger),
                        ).fetchone() is not None
                        if not already_queued:
                            retry_count = db.execute(
                                "SELECT count(*) FROM ci_jobs WHERE kind=? AND sha=? AND pr=0 AND trigger LIKE ?",
                                (kind, sha, f"bundle:slow:{sha}:retry:%"),
                            ).fetchone()[0]
                            if retry_count < MAX_SHARED_RETRIES:
                                db.execute(
                                    "INSERT OR IGNORE INTO ci_jobs(kind,sha,pr,trigger,source_delivery) VALUES (?,?,0,?,?)",
                                    (kind, sha, retry_trigger, delivery),
                                )
                            else:
                                db.execute("""CREATE TABLE IF NOT EXISTS proof_refusals (
                                    job_id INTEGER PRIMARY KEY, reason TEXT NOT NULL
                                )""")
                                db.execute(
                                    "INSERT OR IGNORE INTO proof_refusals VALUES (?, ?)",
                                    (job_id, f"Shared-reward verification exceeded {MAX_SHARED_RETRIES} infrastructure retries"),
                                )
                                logging.error("Shared-reward submission %s exhausted %s retries at job %s",
                                              sha, MAX_SHARED_RETRIES, job_id)
                db.execute("UPDATE desk_outbox SET delivered=1,error=NULL WHERE run=? AND attempt=?",
                           (run, attempt))
            continue
        with db:
            db.execute("""UPDATE desk_outbox SET retries=retries+1,retry_at=?,error=?
                          WHERE run=? AND attempt=?""", (int(time.time()) + delay, message, run, attempt))


def reconcile_superseded(db, url, secret):
    """Notify Desk of queue-superseded private submissions so their unstarted leases are released."""
    if not db.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='jenkins_dispatch_superseded'"
    ).fetchone():
        return
    ensure_superseded_table(db)
    now = int(time.time())
    desk_base = url.removesuffix("/api/verdict") + "/api/desk"
    rows = db.execute(
        """SELECT old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                  task_kind, module, statement_sha256,
                  retries, diag_sent
           FROM jenkins_dispatch_superseded
           WHERE notified = 0 AND retry_at <= ?
           ORDER BY old_job_id LIMIT 20""",
        (now,),
    ).fetchall()
    for (
        old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
        task_kind, module, statement_sha256,
        retries, diag_sent,
    ) in rows:
        # Only private bundles (pr == 0) with full target identity have immutable leases safe to release at Desk.
        if (
            pr != 0
            or not handle
            or not gap
            or not task_kind
            or not module
            or not statement_sha256
            or old_head == new_head
            or not SUBMISSION_SHA.fullmatch(old_head)
            or head_has_active_job(db, pr, old_head)
        ):
            with db:
                db.execute(
                    "UPDATE jenkins_dispatch_superseded SET notified=1, protected=1, error=NULL WHERE old_job_id=?",
                    (old_job_id,),
                )
            continue
        note = f"Superseded in CI queue by newer submission {new_head[:12]} (job {new_job_id})."
        try:
            reply = report_superseded(
                desk_base, secret,
                pr=pr, gap=gap, head=old_head, handle=handle,
                superseded_head=new_head, diagnostic=note,
                task_kind=task_kind, module=module, statement_sha256=statement_sha256,
            )
        except HTTPError as error:
            if error.code == 404:
                # Older Desk without /api/desk/supersede: send diagnostic once and retry supersede after upgrade.
                new_diag_sent = diag_sent
                if not diag_sent:
                    try:
                        report_diagnostic(desk_base, secret, gap=gap, head=old_head, diagnostic=note)
                        new_diag_sent = 1
                    except (HTTPError, URLError, TimeoutError, RuntimeError, ValueError):
                        pass
                delay = min(300, 30 * 2 ** min(retries, 4))
                with db:
                    db.execute(
                        """UPDATE jenkins_dispatch_superseded
                           SET retries=retries+1, retry_at=?, diag_sent=?, error='HTTP 404'
                           WHERE old_job_id=?""",
                        (int(time.time()) + delay, new_diag_sent, old_job_id),
                    )
                continue
            retry_after = error.headers.get("Retry-After", "") if error.headers else ""
            delay = min(3600, 30 * 2 ** min(retries, 7))
            if retry_after.isdecimal():
                delay = max(delay, int(retry_after))
            with db:
                db.execute(
                    """UPDATE jenkins_dispatch_superseded
                       SET retries=retries+1, retry_at=?, error=?
                       WHERE old_job_id=?""",
                    (int(time.time()) + delay, f"HTTP {error.code}", old_job_id),
                )
            continue
        except (URLError, TimeoutError, RuntimeError, ValueError) as error:
            delay = min(3600, 30 * 2 ** min(retries, 7))
            with db:
                db.execute(
                    """UPDATE jenkins_dispatch_superseded
                       SET retries=retries+1, retry_at=?, error=?
                       WHERE old_job_id=?""",
                    (int(time.time()) + delay, type(error).__name__, old_job_id),
                )
            continue
        # Fail closed unless Desk explicitly confirms stored=True and boolean protected=False.
        if not isinstance(reply, dict) or reply.get("stored") is not True:
            delay = min(3600, 30 * 2 ** min(retries, 7))
            with db:
                db.execute(
                    """UPDATE jenkins_dispatch_superseded
                       SET retries=retries+1, retry_at=?, error='invalid_reply'
                       WHERE old_job_id=?""",
                    (int(time.time()) + delay, old_job_id),
                )
            continue
        is_protected = 0 if reply.get("protected") is False else 1
        with db:
            db.execute(
                """UPDATE jenkins_dispatch_superseded
                   SET notified=1, protected=?, error=NULL WHERE old_job_id=?""",
                (is_protected, old_job_id),
            )


def _ticket_marks_shared_or_unreadable(entry):
    """Return True unless ticket.json exists, matches this submission_id, and explicitly is not shared."""
    ticket_path = entry / "ticket.json"
    try:
        if ticket_path.is_symlink():
            return True
        parsed = json.loads(ticket_path.read_text(encoding="utf-8"))
    except (OSError, ValueError, TypeError):
        return True
    if not isinstance(parsed, dict) or parsed.get("submission_id") != entry.name:
        return True
    return bool(parsed.get("shared_rewards"))


def _submission_safe_to_prune(db, head, tables):
    """Return True only for purely-superseded, Desk-confirmed unprotected, unshared private bundles."""
    if (
        "ci_jobs" not in tables
        or "jenkins_dispatches" not in tables
        or "jenkins_dispatch_superseded" not in tables
    ):
        return False
    has_superseded = db.execute(
        """SELECT 1 FROM ci_jobs j
           JOIN jenkins_dispatches d ON d.job_id = j.id
           WHERE j.kind = 'authoritative' AND j.pr = 0 AND j.sha = ? AND d.result = 'SUPERSEDED'
           LIMIT 1""",
        (head,),
    ).fetchone() is not None
    if not has_superseded:
        return False
    has_other = db.execute(
        """SELECT 1 FROM ci_jobs j
           LEFT JOIN jenkins_dispatches d ON d.job_id = j.id
           WHERE j.pr = 0 AND j.sha = ? AND COALESCE(d.result, '') != 'SUPERSEDED'
           LIMIT 1""",
        (head,),
    ).fetchone() is not None
    if has_other:
        return False
    has_settled = db.execute(
        """SELECT 1 FROM jenkins_dispatch_superseded
           WHERE old_head = ? AND notified = 1 AND protected = 0
           LIMIT 1""",
        (head,),
    ).fetchone() is not None
    if not has_settled:
        return False
    blocked = db.execute(
        """SELECT 1 FROM jenkins_dispatch_superseded
           WHERE old_head = ? AND (notified = 0 OR protected = 1)
           LIMIT 1""",
        (head,),
    ).fetchone() is not None
    if blocked:
        return False
    if "desk_runs" in tables and db.execute(
        "SELECT 1 FROM ci_jobs j JOIN desk_runs r ON r.job_id = j.id WHERE j.pr = 0 AND j.sha = ? LIMIT 1",
        (head,),
    ).fetchone() is not None:
        return False
    if "reward_intake" in tables and db.execute(
        "SELECT 1 FROM reward_intake WHERE submission = ? AND shared = 1 LIMIT 1",
        (head,),
    ).fetchone() is not None:
        return False
    if "ci_job_metadata" in tables and db.execute(
        """SELECT 1 FROM ci_jobs j JOIN ci_job_metadata m ON m.job_id = j.id
           WHERE j.pr = 0 AND j.sha = ? AND m.shared = 1 LIMIT 1""",
        (head,),
    ).fetchone() is not None:
        return False
    if "failure_archive_queue" in tables and db.execute(
        "SELECT 1 FROM ci_jobs j JOIN failure_archive_queue q ON q.job_id = j.id WHERE j.pr = 0 AND j.sha = ? AND q.done = 0 LIMIT 1",
        (head,),
    ).fetchone() is not None:
        return False
    if "proof_merges" in tables and db.execute(
        """SELECT 1 FROM ci_jobs j JOIN proof_merges m ON m.job_id = j.id
           WHERE j.pr = 0 AND j.sha = ? AND m.state NOT IN ('merged', 'skipped') LIMIT 1""",
        (head,),
    ).fetchone() is not None:
        return False
    if "active_formal_jobs" in tables and db.execute(
        "SELECT 1 FROM ci_jobs j JOIN active_formal_jobs a ON a.job_id = j.id WHERE j.pr = 0 AND j.sha = ? LIMIT 1",
        (head,),
    ).fetchone() is not None:
        return False
    return True


def _atomic_remove_submission_dir(entry):
    """Move a verified dead submission dir to a .trash- sibling before rmtree so partial I/O errors
    never leave a half-deleted <sha> directory missing ticket.json.

    Returns True if entry was removed from its live <sha> path, False if rename failed.
    """
    trash = entry.parent / f".trash-{entry.name[:12]}-{os.getpid()}-{time.monotonic_ns()}"
    try:
        entry.rename(trash)
    except FileNotFoundError:
        return False
    except OSError as error:
        logging.warning("Could not stage superseded submission %s for removal: %s", entry.name, error)
        return False
    try:
        shutil.rmtree(trash)
    except FileNotFoundError:
        pass
    except OSError as error:
        logging.warning("Deferred cleanup of trashed submission %s: %s", trash.name, error)
    return True


def _sweep_trashed_submissions(root, *, max_delete=50):
    """Best-effort retry cleanup for .trash-* directories whose earlier rmtree hit an I/O error."""
    swept = 0
    try:
        entries = sorted(root.iterdir(), key=lambda p: p.name)
    except OSError:
        return 0
    for entry in entries:
        if swept >= max_delete:
            break
        if not entry.name.startswith(".trash-") or entry.is_symlink():
            continue
        try:
            if not entry.is_dir():
                continue
            shutil.rmtree(entry)
            swept += 1
        except FileNotFoundError:
            continue
        except OSError as error:
            logging.warning("Could not sweep trashed submission %s: %s", entry.name, error)
    return swept


def try_reclaim_superseded_dir(db, submissions_dir, head):
    """Inside the caller's BEGIN IMMEDIATE transaction, atomically reclaim submissions/<head>
    ONLY if scheduled 24h GC already pruned this head (pruned=1) and all GC safety checks still pass.
    Never shortens the 24h retention window for an original bundle that GC has not pruned."""
    if not submissions_dir or not isinstance(head, str) or not SUBMISSION_SHA.fullmatch(head):
        return False
    entry = Path(submissions_dir) / head
    if entry.is_symlink() or not entry.is_dir():
        return False
    if _ticket_marks_shared_or_unreadable(entry):
        return False
    live_tables = {
        row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()
    }
    if not _submission_safe_to_prune(db, head, live_tables):
        return False
    was_pruned = db.execute(
        """SELECT 1 FROM jenkins_dispatch_superseded
           WHERE old_head = ? AND notified = 1 AND protected = 0 AND pruned = 1
           LIMIT 1""",
        (head,),
    ).fetchone() is not None
    has_unpruned = db.execute(
        "SELECT 1 FROM jenkins_dispatch_superseded WHERE old_head = ? AND pruned = 0 LIMIT 1",
        (head,),
    ).fetchone() is not None
    if not was_pruned or has_unpruned:
        return False
    return _atomic_remove_submission_dir(entry)


def prune_stale_submissions(db, submissions_dir, *, min_age_seconds=SUPERSEDED_GC_MIN_AGE, max_delete=50, now=None):
    """Age-based GC for old, Desk-confirmed, purely-superseded private submission directories."""
    if not submissions_dir or db.in_transaction:
        return 0
    root = Path(submissions_dir)
    if root.is_symlink() or not root.is_dir():
        return 0
    _sweep_trashed_submissions(root, max_delete=max_delete)
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
    if (
        "ci_jobs" not in tables
        or "jenkins_dispatches" not in tables
        or "jenkins_dispatch_superseded" not in tables
    ):
        return 0
    ensure_superseded_table(db)
    timestamp = time.time() if now is None else float(now)
    removed = 0
    try:
        entries = sorted(root.iterdir(), key=lambda p: p.name)
    except OSError:
        return 0
    for entry in entries:
        if removed >= max_delete:
            break
        if not SUBMISSION_SHA.fullmatch(entry.name) or entry.is_symlink():
            continue
        try:
            if not entry.is_dir():
                continue
            mtime = entry.stat().st_mtime
            for child_name in ("proof.lean", "proof.kproof", "ticket.json"):
                child = entry / child_name
                if child.exists() and not child.is_symlink():
                    mtime = max(mtime, child.stat().st_mtime)
        except OSError:
            continue
        if timestamp - mtime < min_age_seconds:
            continue
        if _ticket_marks_shared_or_unreadable(entry):
            continue
        # Serialize final DB safety check and directory removal under BEGIN IMMEDIATE so concurrent
        # heartbeats (mark_active_job) or merge/archive records cannot slip in before removal.
        with db:
            if not db.in_transaction:
                db.execute("BEGIN IMMEDIATE")
            live_tables = {
                row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()
            }
            if not _submission_safe_to_prune(db, entry.name, live_tables):
                continue
            if _atomic_remove_submission_dir(entry):
                db.execute(
                    """UPDATE jenkins_dispatch_superseded
                       SET pruned = 1
                       WHERE old_head = ? AND notified = 1 AND protected = 0""",
                    (entry.name,),
                )
                removed += 1
    return removed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--database", required=True, type=Path)
    parser.add_argument("--verdict-url", required=True)
    parser.add_argument("--secret-file", required=True, type=Path)
    args = parser.parse_args()
    submissions_dir = os.environ.get(
        "GOLDBACH_SUBMISSIONS_DIR", str(args.database.resolve().with_name("submissions"))
    )
    with closing(sqlite3.connect(args.database.resolve().as_uri() + "?mode=rw", uri=True, timeout=15)) as db:
        initialize(db)
        enqueue_runner_failures(db, int(time.time() - 3 * 3600) * 1_000_000)
        secret = args.secret_file.read_bytes().strip()
        drain(db, args.verdict_url, secret)
        reconcile_superseded(db, args.verdict_url, secret)
        failure_archive.archived_action(failure_archive.reconcile, db, submissions_dir)
        prune_stale_submissions(db, submissions_dir)


if __name__ == "__main__":
    main()
