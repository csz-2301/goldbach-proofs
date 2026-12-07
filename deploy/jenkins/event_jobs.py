"""Persist routed checks with their exact GitHub revision."""

import json
import logging
import re
import time
from urllib.error import HTTPError

from event_routes import route

SHA = re.compile(r"[0-9a-f]{40}")
COMMENT_GAP = re.compile(r"/goldbach-check\s+(L-[a-z0-9]+(?:-[a-z0-9]+)*)")


def initialize(db):
    db.executescript("""
        CREATE TABLE IF NOT EXISTS routed_deliveries (
            id TEXT PRIMARY KEY
        );
        CREATE TABLE IF NOT EXISTS ci_jobs (
            id INTEGER PRIMARY KEY,
            kind TEXT NOT NULL,
            sha TEXT NOT NULL,
            pr INTEGER NOT NULL,
            trigger TEXT NOT NULL,
            source_delivery TEXT NOT NULL,
            UNIQUE(kind, sha, pr, trigger)
        );
        CREATE TABLE IF NOT EXISTS ci_job_metadata (
            job_id INTEGER PRIMARY KEY,
            handle TEXT NOT NULL,
            gap TEXT NOT NULL,
            task_kind TEXT NOT NULL DEFAULT '',
            module TEXT NOT NULL DEFAULT '',
            statement_sha256 TEXT NOT NULL DEFAULT '',
            shared INTEGER
        );
        CREATE TABLE IF NOT EXISTS reward_intake (
            seq INTEGER PRIMARY KEY AUTOINCREMENT, submission TEXT NOT NULL UNIQUE, gap TEXT NOT NULL,
            source_sha256 TEXT NOT NULL, received_at INTEGER NOT NULL, job_id INTEGER NOT NULL UNIQUE,
            shared INTEGER NOT NULL CHECK(shared IN (0,1)),
            delivered INTEGER NOT NULL DEFAULT 0, refusal_delivered INTEGER NOT NULL DEFAULT 0
        );
        CREATE INDEX IF NOT EXISTS reward_intake_pending ON reward_intake(seq) WHERE shared=1 AND delivered=0;
        CREATE INDEX IF NOT EXISTS reward_intake_shared ON reward_intake(seq) WHERE shared=1;
        CREATE TABLE IF NOT EXISTS intake_clock (id INTEGER PRIMARY KEY CHECK(id=1), stamp INTEGER NOT NULL);
        CREATE TABLE IF NOT EXISTS desk_runs (job_id INTEGER PRIMARY KEY, run_id INTEGER UNIQUE NOT NULL);
    """)
    ensure_superseded_resurrection_guard(db)


def ensure_superseded_table(db):
    """Ensure jenkins_dispatch_superseded and the monotonic resurrection guard trigger exist."""
    db.execute("""CREATE TABLE IF NOT EXISTS jenkins_dispatch_superseded (
        old_job_id INTEGER PRIMARY KEY, new_job_id INTEGER NOT NULL,
        pr INTEGER NOT NULL, old_head TEXT NOT NULL, new_head TEXT NOT NULL,
        handle TEXT NOT NULL, gap TEXT NOT NULL,
        task_kind TEXT NOT NULL DEFAULT '', module TEXT NOT NULL DEFAULT '',
        statement_sha256 TEXT NOT NULL DEFAULT '',
        retries INTEGER NOT NULL DEFAULT 0, retry_at INTEGER NOT NULL DEFAULT 0,
        notified INTEGER NOT NULL DEFAULT 0,
        protected INTEGER NOT NULL DEFAULT 1, diag_sent INTEGER NOT NULL DEFAULT 0,
        pruned INTEGER NOT NULL DEFAULT 0,
        error TEXT
    )""")
    ensure_superseded_resurrection_guard(db)


def head_has_active_job(db, pr, head):
    """Return True if any non-terminal authoritative job still owns (pr, head)."""
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
    if "ci_jobs" not in tables:
        return False
    if "jenkins_dispatches" in tables:
        row = db.execute(
            """SELECT 1 FROM ci_jobs j
               LEFT JOIN jenkins_dispatches d ON d.job_id = j.id
               WHERE j.kind = 'authoritative' AND j.pr = ? AND j.sha = ?
                 AND d.result IS NULL
               LIMIT 1""",
            (pr, head),
        ).fetchone()
    else:
        row = db.execute(
            "SELECT 1 FROM ci_jobs WHERE kind='authoritative' AND pr=? AND sha=? LIMIT 1",
            (pr, head),
        ).fetchone()
    return row is not None


def ensure_superseded_resurrection_guard(db):
    """Prevent a dead SUPERSEDED private submission_id from resurrecting in ci_jobs."""
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
    if "ci_jobs" not in tables or "jenkins_dispatches" not in tables:
        return
    db.execute("""CREATE TRIGGER IF NOT EXISTS prevent_superseded_bundle_resurrection
        BEFORE INSERT ON ci_jobs
        WHEN NEW.kind = 'authoritative' AND NEW.pr = 0
          AND EXISTS (
              SELECT 1 FROM ci_jobs j
              JOIN jenkins_dispatches d ON d.job_id = j.id
              WHERE j.kind = 'authoritative' AND j.pr = 0 AND j.sha = NEW.sha AND d.result = 'SUPERSEDED'
          )
          AND NOT EXISTS (
              SELECT 1 FROM ci_jobs j
              LEFT JOIN jenkins_dispatches d ON d.job_id = j.id
              WHERE j.kind = 'authoritative' AND j.pr = 0 AND j.sha = NEW.sha AND d.result IS NULL
          )
        BEGIN
            SELECT RAISE(IGNORE);
        END""")


def intake_time(db):
    # Called under the intake write lock. A later upload cannot be backdated across a cutoff.
    # If the wall clock falls back, keep counting elapsed seconds from the retained watermark.
    # Keep this sample separate so older senders can still write the two-column clock.
    db.execute("""CREATE TABLE IF NOT EXISTS intake_clock_sample (
        id INTEGER PRIMARY KEY CHECK(id=1), clock_offset INTEGER NOT NULL)""")
    wall = int(time.time())
    stamp = db.execute("""INSERT INTO intake_clock VALUES (1,?) ON CONFLICT(id) DO UPDATE SET
        stamp=max(stamp, excluded.stamp + COALESCE((SELECT clock_offset FROM intake_clock_sample WHERE id=1), 0))
        RETURNING stamp""", (wall,)).fetchone()[0]
    db.execute("INSERT OR REPLACE INTO intake_clock_sample VALUES (1,?)", (stamp - wall,))
    return stamp


def receipt_payload(db, job_id):
    row = db.execute("""SELECT submission,gap,source_sha256,received_at FROM reward_intake
                        WHERE submission=(SELECT sha FROM ci_jobs WHERE id=? AND kind='authoritative' AND pr=0)""",
                     (job_id,)).fetchone()
    if row is None:
        raise ValueError("Shared-reward job has no durable intake receipt")
    return dict(zip(("submission","gap","source_sha256","received_at"), row))


def deliver_reward_receipt(db, job, post):
    payload = receipt_payload(db, job)
    if post("reward-receipt", payload) != {"stored": True}:
        raise ValueError("Desk did not acknowledge receipt")
    with db:
        db.execute("""UPDATE reward_intake SET delivered=1,
                      refusal_delivered=CASE WHEN refusal_delivered=-1 THEN 0 ELSE refusal_delivered END
                      WHERE submission=?""", (payload["submission"],))


def sync_reward_intake(db, post):
    if not db.execute("SELECT 1 FROM reward_intake WHERE shared=1 LIMIT 1").fetchone():
        return
    with db:
        db.execute("BEGIN IMMEDIATE")
        through = intake_time(db)
        last = db.execute("SELECT max(seq) FROM reward_intake WHERE shared=1").fetchone()[0]
    # Later arrivals have received_at >= through, even after a clock adjustment.
    for seq, job in db.execute("SELECT seq,job_id FROM reward_intake WHERE shared=1 AND delivered=0 AND seq<=? ORDER BY seq",
                               (last,)).fetchall():
        try:
            deliver_reward_receipt(db, job, post)
        except HTTPError as error:
            if error.code in (400, 409):
                logging.error("Desk rejected reward receipt seq=%s job=%s with HTTP %s; quarantining", seq, job, error.code)
                with db:
                    db.execute("UPDATE reward_intake SET delivered=-1 WHERE seq=? AND delivered=0", (seq,))
                continue
            raise
    if db.execute("SELECT 1 FROM sqlite_master WHERE name='proof_refusals'").fetchone():
        refused = db.execute("""SELECT DISTINCT i.job_id,i.delivered FROM reward_intake i JOIN ci_jobs j ON j.sha=i.submission AND j.pr=0
                                JOIN proof_refusals f ON f.job_id=j.id
                                WHERE i.shared=1 AND i.refusal_delivered=0 AND i.delivered IN (-1,1)""").fetchall()
        for job, delivered in refused:
            try:
                reply = post("reward-receipt", {**receipt_payload(db, job), "refused": True})
            except HTTPError as error:
                if error.code in (400, 409):
                    logging.error("Desk rejected reward refusal job=%s with HTTP %s; quarantining", job, error.code)
                    with db:
                        db.execute("""UPDATE reward_intake SET refusal_delivered=-1
                                      WHERE job_id=? AND delivered=? AND refusal_delivered=0""", (job, delivered))
                    continue
                raise
            if reply != {"stored": True}:
                raise ValueError("Desk did not acknowledge refusal")
            with db:
                db.execute("UPDATE reward_intake SET refusal_delivered=1,delivered=1 WHERE job_id=?", (job,))
    if post("reward-cutoff", {"through": through}) != {"stored": True}:
        raise ValueError("Desk did not acknowledge intake cutoff")


def record_job_metadata(db, job_id, *, handle, gap, task_kind="", module="", statement_sha256="", shared=None):
    """Persist verified submitter/target metadata alongside a queued ci_jobs row."""
    if not isinstance(handle, str) or not handle.strip() or not isinstance(gap, str) or not gap.strip():
        return
    shared_val = None if shared is None else (1 if shared else 0)
    db.execute(
        """INSERT OR REPLACE INTO ci_job_metadata
           (job_id, handle, gap, task_kind, module, statement_sha256, shared)
           VALUES (?, ?, ?, ?, ?, ?, ?)""",
        (
            job_id,
            handle.strip(),
            gap.strip(),
            task_kind.strip() if isinstance(task_kind, str) else "",
            module.strip() if isinstance(module, str) else "",
            statement_sha256.strip() if isinstance(statement_sha256, str) else "",
            shared_val,
        ),
    )


def _extract_comment_metadata(payload):
    if not isinstance(payload, dict):
        return None, None
    comment = payload.get("comment") if isinstance(payload.get("comment"), dict) else {}
    issue = payload.get("issue") if isinstance(payload.get("issue"), dict) else {}
    comment_user = comment.get("user") if isinstance(comment.get("user"), dict) else {}
    issue_user = issue.get("user") if isinstance(issue.get("user"), dict) else {}
    login = comment_user.get("login") or issue_user.get("login")
    if not isinstance(login, str) or not login.strip():
        return None, None
    body = comment.get("body")
    match = COMMENT_GAP.fullmatch(body.strip()) if isinstance(body, str) else None
    gap = match.group(1) if match is not None else None
    return login.strip(), gap


def enqueue_delivery(db, delivery_id, event, payload, changed_paths, *,
                     comment_head=None, grh_enabled=True):
    """The consumer supplies API-verified changed paths and the current comment PR head."""
    if event == "pull_request":
        sha = payload["pull_request"]["head"]["sha"]
        pr = payload["number"]
    elif event == "issue_comment":
        sha = comment_head
        pr = payload["issue"]["number"]
    else:
        sha = payload.get("after")
        pr = 0

    jobs = route(event, payload, None if changed_paths is None else tuple(changed_paths),
                 grh_enabled=grh_enabled)
    if jobs and (not isinstance(sha, str) or not SHA.fullmatch(sha) or sha == "0" * 40
                 or type(pr) is not int or pr < (0 if event == "push" else 1)):
        raise ValueError("Delivery does not identify a valid revision")

    with db:
        added = db.execute("INSERT OR IGNORE INTO routed_deliveries VALUES (?)",
                           (delivery_id,))
        if not added.rowcount:
            return 0
        count = 0
        for kind in jobs:
            trigger = str(payload["comment"]["id"]) if kind == "authoritative" else ""
            result = db.execute(
                """INSERT OR IGNORE INTO ci_jobs
                (kind, sha, pr, trigger, source_delivery) VALUES (?, ?, ?, ?, ?)""",
                (kind, sha, pr, trigger, delivery_id),
            )
            count += result.rowcount
            if kind == "authoritative":
                handle, gap = _extract_comment_metadata(payload)
                if handle and gap:
                    row = db.execute(
                        "SELECT id FROM ci_jobs WHERE kind=? AND sha=? AND pr=? AND trigger=?",
                        (kind, sha, pr, trigger),
                    ).fetchone()
                    if row is not None:
                        record_job_metadata(db, row[0], handle=handle, gap=gap)
        return count


def pending_deliveries(db, limit=20):
    rows = db.execute("""SELECT d.id, d.event, d.body FROM deliveries d
                         WHERE NOT EXISTS (SELECT 1 FROM routed_deliveries r WHERE r.id=d.id)
                         ORDER BY d.rowid LIMIT ?""", (limit,))
    return [(delivery, event, json.loads(body)) for delivery, event, body in rows]

def desk_run_id(db, job_id):
    """Reserve a time-ordered numeric ID once for an authoritative job."""
    with db:
        db.execute("""INSERT OR IGNORE INTO desk_runs (job_id, run_id)
                      SELECT id, max(?, (SELECT coalesce(max(run_id), 0) + 1 FROM desk_runs))
                      FROM ci_jobs WHERE id=? AND kind='authoritative'""",
                   (time.time_ns() // 1000, job_id))
        row = db.execute("SELECT run_id FROM desk_runs WHERE job_id=?", (job_id,)).fetchone()
        if not row:
            raise ValueError("Only authoritative jobs can acquire a desk run ID")
        return row[0]
