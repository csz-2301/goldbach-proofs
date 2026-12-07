"""Persist Jenkins dispatches and collect results for queued CI tasks."""

import json
import logging
import os
import re
import time
from pathlib import Path
from urllib.error import HTTPError, URLError

from dispatch_queue import FifoQueuePolicy, QueuedJob, build_policy, configured_policy_name
from event_jobs import ensure_superseded_table, head_has_active_job

# Jenkins confirms an enqueue with a queue item and then a build. A dispatch that never
# reaches either would hold its slot forever, so an unconfirmed dispatch expires after this.
UNCONFIRMED_TTL = 8 * 3600
LANE_ORDER = ("fast", "slow_bundle", "slow_pr", "other")
AUTHORITATIVE_LANES = frozenset({"fast", "slow_bundle", "slow_pr"})
SUBMISSION_SHA = re.compile(r"[0-9a-f]{40}", re.ASCII)
COMMENT_GAP_COMMAND = re.compile(r"/goldbach-check\s+(L-[a-z0-9]+(?:-[a-z0-9]+)*)")
SQLITE_BATCH_SIZE = 500


def _ensure_queue_state_table(db):
    db.execute("""CREATE TABLE IF NOT EXISTS jenkins_dispatch_queue_state (
        lane TEXT PRIMARY KEY, state TEXT NOT NULL
    )""")


def initialize(db):
    db.execute("""CREATE TABLE IF NOT EXISTS jenkins_dispatches (
        job_id INTEGER PRIMARY KEY, jenkins_job TEXT NOT NULL,
        queue_id INTEGER, build_number INTEGER, result TEXT
    )""")
    db.execute("""CREATE TABLE IF NOT EXISTS jenkins_dispatch_times (
        job_id INTEGER PRIMARY KEY, dispatched_at INTEGER NOT NULL
    )""")
    _ensure_queue_state_table(db)
    ensure_superseded_table(db)


TOTAL_AUTHORITATIVE_SLOTS = 13
FAST_TRACK_RESERVE = 4
MAX_SLOW_AUTHORITATIVE_INFLIGHT = TOTAL_AUTHORITATIVE_SLOTS - FAST_TRACK_RESERVE
# Temporary slots that only pull request checks may use, to drain a backlog. Unset or 0
# keeps the normal schedule, so removing the override closes them again.
PR_BACKLOG_SLOTS = max(0, int(os.environ.get("GOLDBACH_PR_BACKLOG_SLOTS", "0")))


def slow_authoritative_cap(fast_inflight):
    """Slow jobs fill every slot the fast lane is not using, up to the runner's slow limit.

    The runner admits MAX_SLOW_FORMAL_CHECKS slow checks at once, and the fast lane's
    reserved slots stay free because slow jobs never exceed TOTAL - FAST_TRACK_RESERVE.
    """
    return min(MAX_SLOW_AUTHORITATIVE_INFLIGHT, max(0, TOTAL_AUTHORITATIVE_SLOTS - fast_inflight))


def fast_authoritative_cap(slow_inflight):
    """Fast jobs use their reserved slots first and only then borrow idle slow slots."""
    return max(FAST_TRACK_RESERVE, TOTAL_AUTHORITATIVE_SLOTS - slow_inflight)


def pr_backlog_cap(fast_inflight, slow_inflight):
    """Pull request checks may also use the temporary backlog slots; private bundles may not."""
    return min(MAX_SLOW_AUTHORITATIVE_INFLIGHT + PR_BACKLOG_SLOTS,
               max(0, TOTAL_AUTHORITATIVE_SLOTS + PR_BACKLOG_SLOTS - fast_inflight))


def is_fast_bundle(pr, trigger):
    return pr == 0 and isinstance(trigger, str) and trigger.startswith("bundle:fast:")


def _resolve_submissions_dir(db, submissions_dir=None):
    if submissions_dir is not None:
        return Path(submissions_dir)
    env_dir = os.environ.get("GOLDBACH_SUBMISSIONS_DIR")
    if env_dir:
        return Path(env_dir)
    try:
        rows = db.execute("PRAGMA database_list").fetchall()
    except Exception:
        return None
    for _, name, filename in rows:
        if name == "main" and filename:
            return Path(filename).resolve().with_name("submissions")
    return None


def _table_exists(db, table_name):
    return db.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name=?",
        (table_name,),
    ).fetchone() is not None


def _read_bundle_ticket(submissions_dir, sha):
    """Read and validate ticket.json directly (avoiding is_file() which swallows PermissionError in 3.12+).

    Returns (ticket_dict_or_None, read_error_bool) so I/O, decode, or identity errors fail closed.
    """
    if submissions_dir is None or not isinstance(sha, str) or not SUBMISSION_SHA.fullmatch(sha):
        return None, False
    ticket_path = submissions_dir / sha / "ticket.json"
    try:
        if ticket_path.is_symlink():
            return None, True
        parsed = json.loads(ticket_path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return None, False
    except (OSError, ValueError, TypeError):
        return None, True
    if (
        not isinstance(parsed, dict)
        or parsed.get("submission_id") != sha
        or not isinstance(parsed.get("handle"), str)
        or not parsed["handle"].strip()
        or not isinstance(parsed.get("gap"), str)
        or not parsed["gap"].strip()
    ):
        return None, True
    return parsed, False


def _parse_pr_delivery_body(body):
    if not body:
        return None, None
    try:
        payload = json.loads(body)
    except (ValueError, TypeError):
        return None, None
    if not isinstance(payload, dict):
        return None, None
    comment = payload.get("comment") if isinstance(payload.get("comment"), dict) else {}
    issue = payload.get("issue") if isinstance(payload.get("issue"), dict) else {}
    comment_user = comment.get("user") if isinstance(comment.get("user"), dict) else {}
    issue_user = issue.get("user") if isinstance(issue.get("user"), dict) else {}
    login = comment_user.get("login") or issue_user.get("login")
    if not isinstance(login, str) or not login.strip():
        return None, None
    raw_body = comment.get("body")
    match = COMMENT_GAP_COMMAND.fullmatch(raw_body.strip()) if isinstance(raw_body, str) else None
    gap = match.group(1) if match is not None else ""
    return login.strip(), gap


def _load_job_metadata(db, job_ids):
    if not job_ids or not _table_exists(db, "ci_job_metadata"):
        return {}
    meta = {}
    ids = list(job_ids)
    for start in range(0, len(ids), SQLITE_BATCH_SIZE):
        chunk = ids[start:start + SQLITE_BATCH_SIZE]
        placeholders = ",".join("?" for _ in chunk)
        rows = db.execute(
            f"""SELECT job_id, handle, gap, task_kind, module, statement_sha256, shared
                FROM ci_job_metadata WHERE job_id IN ({placeholders})""",
            chunk,
        ).fetchall()
        for job_id, handle, gap, task_kind, module, statement_sha256, shared in rows:
            meta[job_id] = {
                "handle": handle,
                "gap": gap,
                "task_kind": task_kind or "",
                "module": module or "",
                "statement_sha256": statement_sha256 or "",
                "shared": shared,
            }
    return meta


def _load_shared_submissions(db, bundle_shas):
    if not bundle_shas or not _table_exists(db, "reward_intake"):
        return set()
    shared = set()
    shas = list(dict.fromkeys(bundle_shas))
    for start in range(0, len(shas), SQLITE_BATCH_SIZE):
        chunk = shas[start:start + SQLITE_BATCH_SIZE]
        placeholders = ",".join("?" for _ in chunk)
        rows = db.execute(
            f"SELECT submission FROM reward_intake WHERE shared=1 AND submission IN ({placeholders})",
            chunk,
        ).fetchall()
        shared.update(row[0] for row in rows)
    return shared


def _load_pr_deliveries(db, delivery_ids):
    if not delivery_ids or not _table_exists(db, "deliveries"):
        return {}
    bodies = {}
    ids = list(dict.fromkeys(d for d in delivery_ids if d))
    for start in range(0, len(ids), SQLITE_BATCH_SIZE):
        chunk = ids[start:start + SQLITE_BATCH_SIZE]
        placeholders = ",".join("?" for _ in chunk)
        rows = db.execute(
            f"SELECT id, body FROM deliveries WHERE id IN ({placeholders})",
            chunk,
        ).fetchall()
        for delivery_id, body in rows:
            bodies[delivery_id] = body
    return bodies


def _lane_for_row(kind, pr, trigger):
    if kind == "authoritative":
        if is_fast_bundle(pr, trigger):
            return "fast"
        if pr == 0:
            return "slow_bundle"
        return "slow_pr"
    return "other"


def _bundle_target_key(gap, task_kind="", module="", statement_sha256=""):
    return f"bundle:{gap}:{task_kind}:{module}:{statement_sha256}"


def _classify_job(row, name, lane, *, submissions_dir, job_metadata, shared_submissions, delivery_bodies):
    job_id, kind, sha, pr, trigger, source_delivery = row
    meta = job_metadata.get(job_id)

    if lane in ("fast", "slow_bundle"):
        meta_shared = meta.get("shared") if meta else None
        meta_handle = meta["handle"].strip() if (meta and isinstance(meta.get("handle"), str)) else ""
        meta_gap = meta["gap"].strip() if (meta and isinstance(meta.get("gap"), str)) else ""
        meta_kind = meta["task_kind"].strip() if (meta and isinstance(meta.get("task_kind"), str)) else ""
        meta_module = meta["module"].strip() if (meta and isinstance(meta.get("module"), str)) else ""
        meta_stmt = meta["statement_sha256"].strip() if (meta and isinstance(meta.get("statement_sha256"), str)) else ""
        meta_complete = bool(
            meta_handle and meta_gap and meta_kind and meta_module and meta_stmt and meta_shared in (0, 1)
        )
        if meta_complete:
            is_shared = (meta_shared == 1) or (sha in shared_submissions)
            return QueuedJob(
                job_id=job_id, kind=kind, sha=sha, pr=pr, trigger=trigger, name=name,
                lane=lane,
                user=f"user:{meta_handle.casefold()}",
                problem=_bundle_target_key(meta_gap, meta_kind, meta_module, meta_stmt),
                dedup=not is_shared,
                handle=meta_handle,
                gap=meta_gap,
                task_kind=meta_kind,
                module=meta_module,
                statement_sha256=meta_stmt,
            )

        ticket, ticket_error = _read_bundle_ticket(submissions_dir, sha)
        handle = meta_handle or (ticket.get("handle") if ticket else None)
        gap = meta_gap or (ticket.get("gap") if ticket else None)
        if isinstance(handle, str) and handle.strip() and isinstance(gap, str) and gap.strip():
            clean_handle = handle.strip()
            clean_gap = gap.strip()
            task_kind = meta_kind or (
                ticket.get("kind") if ticket and isinstance(ticket.get("kind"), str) else ""
            )
            module = meta_module or (
                ticket.get("module") if ticket and isinstance(ticket.get("module"), str) else ""
            )
            statement_sha256 = meta_stmt or (
                ticket.get("statement_sha256") if ticket and isinstance(ticket.get("statement_sha256"), str) else ""
            )
            is_shared = (
                (meta_shared == 1)
                or (bool(ticket.get("shared_rewards")) if ticket else False)
                or (sha in shared_submissions)
            )
            shared_known_false = (
                ticket is not None and not bool(ticket.get("shared_rewards"))
            )
            has_full_target = bool(task_kind.strip() and module.strip() and statement_sha256.strip())
            can_dedup = (not is_shared) and (not ticket_error) and shared_known_false and has_full_target
            return QueuedJob(
                job_id=job_id, kind=kind, sha=sha, pr=pr, trigger=trigger, name=name,
                lane=lane,
                user=f"user:{clean_handle.casefold()}",
                problem=_bundle_target_key(clean_gap, task_kind.strip(), module.strip(), statement_sha256.strip()),
                dedup=can_dedup,
                handle=clean_handle,
                gap=clean_gap,
                task_kind=task_kind.strip(),
                module=module.strip(),
                statement_sha256=statement_sha256.strip(),
            )
        return QueuedJob(
            job_id=job_id, kind=kind, sha=sha, pr=pr, trigger=trigger, name=name,
            lane=lane, user=f"job:{job_id}", problem=f"job:{job_id}", dedup=False,
        )

    if lane == "slow_pr":
        handle = meta["handle"].strip() if (meta and isinstance(meta.get("handle"), str)) else ""
        gap = meta["gap"].strip() if (meta and isinstance(meta.get("gap"), str)) else ""
        if not handle or not gap:
            parsed_handle, parsed_gap = _parse_pr_delivery_body(delivery_bodies.get(source_delivery))
            handle = handle or (parsed_handle or "")
            gap = gap or (parsed_gap or "")
        if handle:
            # Scope PR deduplication to the same PR so an unregistered PR never supersedes another PR.
            problem_key = f"pr:{pr}:{gap}" if gap else f"pr:{pr}"
            return QueuedJob(
                job_id=job_id, kind=kind, sha=sha, pr=pr, trigger=trigger, name=name,
                lane=lane,
                user=f"user:{handle.casefold()}",
                problem=problem_key,
                dedup=True,
                handle=handle,
                gap=gap,
            )
        return QueuedJob(
            job_id=job_id, kind=kind, sha=sha, pr=pr, trigger=trigger, name=name,
            lane=lane, user=f"pr:{pr}", problem=f"pr:{pr}", dedup=False,
        )

    return QueuedJob(
        job_id=job_id, kind=kind, sha=sha, pr=pr, trigger=trigger, name=name,
        lane=lane, user=f"job:{job_id}", problem=f"job:{job_id}", dedup=False,
    )


def _lane_has_capacity(lane, fast_inflight, slow_inflight):
    if lane == "fast":
        return fast_inflight < fast_authoritative_cap(slow_inflight)
    if lane == "slow_bundle":
        return slow_inflight < slow_authoritative_cap(fast_inflight)
    if lane == "slow_pr":
        return slow_inflight < pr_backlog_cap(fast_inflight, slow_inflight)
    return True


def _load_queue_states(db):
    if not _table_exists(db, "jenkins_dispatch_queue_state"):
        return {}
    states = {}
    for lane, raw in db.execute("SELECT lane, state FROM jenkins_dispatch_queue_state").fetchall():
        try:
            states[lane] = json.loads(raw)
        except (ValueError, TypeError):
            continue
    return states


def _write_queue_state(db, lane, state):
    if state is None:
        return
    db.execute(
        "INSERT OR REPLACE INTO jenkins_dispatch_queue_state (lane, state) VALUES (?, ?)",
        (lane, json.dumps(state, sort_keys=True, separators=(",", ":"))),
    )


def _clear_queue_states(db):
    if _table_exists(db, "jenkins_dispatch_queue_state"):
        with db:
            db.execute("DELETE FROM jenkins_dispatch_queue_state")


def _write_superseded_records(db, superseded_pairs):
    """Record SUPERSEDED markers and Desk settlement rows inside the caller's write transaction."""
    if not superseded_pairs:
        return
    # Collapse transitive replacement chains (e.g. A -> B -> A) to the final winning job.
    direct_replacement = {stale.job_id: replacement for stale, replacement in superseded_pairs}

    def final_winner(job):
        seen = {job.job_id}
        curr = job
        while curr.job_id in direct_replacement:
            nxt = direct_replacement[curr.job_id]
            if nxt.job_id in seen:
                break
            seen.add(nxt.job_id)
            curr = nxt
        return curr

    marked = []
    for stale, replacement in superseded_pairs:
        winner = final_winner(replacement)
        inserted = db.execute(
            "INSERT OR IGNORE INTO jenkins_dispatches (job_id,jenkins_job,result) VALUES (?,?,'SUPERSEDED')",
            (stale.job_id, stale.name),
        ).rowcount
        if inserted:
            marked.append((stale, winner))

    for stale, winner in marked:
        # Only private bundles (pr == 0) with complete target identity and no remaining live job settle at Desk.
        if (
            stale.pr == 0
            and stale.handle
            and stale.gap
            and stale.task_kind
            and stale.module
            and stale.statement_sha256
            and stale.sha != winner.sha
            and not head_has_active_job(db, 0, stale.sha)
        ):
            db.execute(
                """INSERT OR IGNORE INTO jenkins_dispatch_superseded
                   (old_job_id, new_job_id, pr, old_head, new_head, handle, gap,
                    task_kind, module, statement_sha256)
                   VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                (stale.job_id, winner.job_id, stale.pr, stale.sha, winner.sha,
                 stale.handle, stale.gap, stale.task_kind, stale.module, stale.statement_sha256),
            )
        logging.info(
            "Superseded pending job %s (%s on %s) with newer job %s",
            stale.job_id, stale.user, stale.problem, winner.job_id,
        )


def _find_newer_concurrent_job(db, job, *, job_names, submissions_dir, first_formal_job_id, formal_canary_pr):
    """Re-check inside a write transaction whether a newer job for the same target arrived or was claimed."""
    if not job.dedup or job.lane not in AUTHORITATIVE_LANES:
        return None
    if job.lane in ("fast", "slow_bundle"):
        candidates = db.execute(
            """SELECT j.id, j.kind, j.sha, j.pr, j.trigger, j.source_delivery FROM ci_jobs j
               LEFT JOIN jenkins_dispatches d ON d.job_id = j.id
               WHERE j.id > ? AND j.kind = 'authoritative' AND j.pr = 0
                 AND COALESCE(d.result, '') != 'SUPERSEDED'
               ORDER BY j.id DESC""",
            (job.job_id,),
        ).fetchall()
    else:
        candidates = db.execute(
            """SELECT j.id, j.kind, j.sha, j.pr, j.trigger, j.source_delivery FROM ci_jobs j
               LEFT JOIN jenkins_dispatches d ON d.job_id = j.id
               WHERE j.id > ? AND j.kind = 'authoritative' AND j.pr = ?
                 AND COALESCE(d.result, '') != 'SUPERSEDED'
               ORDER BY j.id DESC""",
            (job.job_id, job.pr),
        ).fetchall()
    if not candidates:
        return None
    cand_ids = [r[0] for r in candidates]
    cand_meta = _load_job_metadata(db, cand_ids)
    cand_shas = [r[2] for r in candidates if r[3] == 0]
    cand_shared = _load_shared_submissions(db, cand_shas)
    cand_deliveries = _load_pr_deliveries(
        db,
        [
            r[5] for r in candidates
            if r[3] > 0 and (
                r[0] not in cand_meta
                or not cand_meta[r[0]]["handle"].strip()
                or not cand_meta[r[0]]["gap"].strip()
            )
        ],
    )
    for row in candidates:
        cid, kind, sha, pr, trigger, _ = row
        if cid < first_formal_job_id:
            continue
        if formal_canary_pr is not None and pr != formal_canary_pr:
            continue
        name = job_names.get(kind + '-pr', job_names.get(kind)) if pr else job_names.get(kind)
        if name is None:
            continue
        meta_row = cand_meta.get(cid)
        if meta_row is not None:
            m_handle = meta_row["handle"].strip()
            m_gap = meta_row["gap"].strip()
            if (m_handle and m_handle.casefold() != job.handle.casefold()) or (m_gap and m_gap != job.gap):
                continue
        lane = _lane_for_row(kind, pr, trigger)
        classified = _classify_job(
            row, name, lane,
            submissions_dir=submissions_dir,
            job_metadata=cand_meta,
            shared_submissions=cand_shared,
            delivery_bodies=cand_deliveries,
        )
        if classified.dedup and classified.user == job.user and classified.problem == job.problem:
            return classified
    return None


def _enqueue_and_record(db, client, *, job_id, name, sha, pr, trigger, lane,
                        fast_inflight, slow_inflight, on_refusal=None):
    """Send a claimed job to Jenkins, rolling back on explicit client refusal (400/401/403/404/405)."""
    is_fast_auth = lane == "fast"
    is_slow_auth = lane in ("slow_bundle", "slow_pr")
    if is_fast_auth:
        fast_inflight += 1
    elif is_slow_auth:
        slow_inflight += 1
    try:
        queue = client.enqueue(name, {"CI_JOB_ID": job_id, "CI_HEAD": sha,
                                      "CI_PR": pr, "CI_TRIGGER": trigger})
    except HTTPError as error:
        if error.code in (400, 401, 403, 404, 405):
            with db:
                db.execute("DELETE FROM jenkins_dispatches WHERE job_id=? AND queue_id IS NULL",
                           (job_id,))
                db.execute("DELETE FROM jenkins_dispatch_times WHERE job_id=?", (job_id,))
                if on_refusal is not None:
                    on_refusal()
            if is_fast_auth:
                fast_inflight -= 1
            elif is_slow_auth:
                slow_inflight -= 1
        logging.warning("Jenkins enqueue for job %s returned HTTP %s", job_id, error.code)
        return fast_inflight, slow_inflight
    except (URLError, TimeoutError, RuntimeError) as error:
        # Jenkins may have received the request. Reconcile instead of submitting again.
        logging.warning("Jenkins enqueue for job %s is unconfirmed (%s)", job_id, type(error).__name__)
        return fast_inflight, slow_inflight
    with db:
        db.execute("UPDATE jenkins_dispatches SET queue_id=? WHERE job_id=?", (queue, job_id))
    return fast_inflight, slow_inflight


def _dispatch_fifo(db, client, eligible_rows, fast_inflight, slow_inflight, prepare):
    """Legacy FIFO dispatch order: fast bundles, slow bundles, then PRs/other interleaved by job id."""
    _clear_queue_states(db)

    def sort_key(item):
        row, _name, lane = item
        tier = 2 if lane == "fast" else (1 if lane == "slow_bundle" else 0)
        return (-tier, row[0])

    for row, name, lane in sorted(eligible_rows, key=sort_key):
        job_id, kind, sha, pr, trigger, _ = row
        if not _lane_has_capacity(lane, fast_inflight, slow_inflight):
            continue
        if prepare is not None and prepare(job_id, kind, sha, pr, name) is False:
            continue
        with db:
            claimed = db.execute(
                "INSERT OR IGNORE INTO jenkins_dispatches (job_id,jenkins_job) VALUES (?,?)",
                (job_id, name),
            ).rowcount
            if claimed:
                db.execute(
                    "INSERT OR REPLACE INTO jenkins_dispatch_times (job_id,dispatched_at) VALUES (?,?)",
                    (job_id, int(time.time())),
                )
        if not claimed:
            continue
        fast_inflight, slow_inflight = _enqueue_and_record(
            db, client,
            job_id=job_id, name=name, sha=sha, pr=pr, trigger=trigger, lane=lane,
            fast_inflight=fast_inflight, slow_inflight=slow_inflight,
        )


def dispatch(db, client, job_names, prepare=None, *, first_job_id=1,
             first_formal_job_id=1, formal_canary_pr=None,
             submissions_dir=None, policy_factory=None):
    """Dispatch configured jobs using the active queueing policy.

    An ambiguous enqueue requires reconciliation.
    """
    fast_inflight, slow_inflight = db.execute("""
        SELECT
            COALESCE(SUM(CASE WHEN j.pr = 0 AND j.trigger LIKE 'bundle:fast:%' THEN 1 ELSE 0 END), 0),
            COALESCE(SUM(CASE WHEN NOT (j.pr = 0 AND j.trigger LIKE 'bundle:fast:%') THEN 1 ELSE 0 END), 0)
        FROM jenkins_dispatches d
        JOIN ci_jobs j ON j.id = d.job_id
        WHERE d.result IS NULL AND j.kind = 'authoritative'
    """).fetchone()
    rows = db.execute("""SELECT id,kind,sha,pr,trigger,source_delivery FROM ci_jobs j
                         WHERE j.id>=? AND NOT EXISTS (
                             SELECT 1 FROM jenkins_dispatches d WHERE d.job_id=j.id)
                         ORDER BY j.id""",
                      (first_job_id,)).fetchall()

    # Apply pure admission filters before deduplication so out-of-scope jobs never supersede in-scope ones.
    eligible_rows = []
    for row in rows:
        job_id, kind, sha, pr, trigger, _ = row
        name = job_names.get(kind + '-pr', job_names.get(kind)) if pr else job_names.get(kind)
        if name is None:
            continue
        if kind == "authoritative":
            if job_id < first_formal_job_id:
                continue
            if formal_canary_pr is not None and pr != formal_canary_pr:
                continue
        eligible_rows.append((row, name, _lane_for_row(kind, pr, trigger)))

    lane_policies = {}
    for lane in LANE_ORDER:
        if lane in AUTHORITATIVE_LANES:
            lane_policies[lane] = policy_factory(lane) if policy_factory is not None else build_policy()
        else:
            lane_policies[lane] = FifoQueuePolicy()

    if (policy_factory is None and configured_policy_name() == "fifo") or all(
        isinstance(lane_policies[lane], FifoQueuePolicy) for lane in AUTHORITATIVE_LANES
    ):
        _dispatch_fifo(db, client, eligible_rows, fast_inflight, slow_inflight, prepare)
        return

    persisted_states = _load_queue_states(db)
    for lane in AUTHORITATIVE_LANES:
        if lane in persisted_states:
            lane_policies[lane].restore_state(persisted_states[lane])

    resolved_submissions = _resolve_submissions_dir(db, submissions_dir)
    auth_job_ids = [row[0] for row, _, lane in eligible_rows if lane in AUTHORITATIVE_LANES]
    job_metadata = _load_job_metadata(db, auth_job_ids)
    bundle_shas = [row[2] for row, _, lane in eligible_rows if lane in ("fast", "slow_bundle")]
    shared_submissions = _load_shared_submissions(db, bundle_shas)
    missing_pr_deliveries = [
        row[5] for row, _, lane in eligible_rows
        if lane == "slow_pr" and (
            row[0] not in job_metadata
            or not job_metadata[row[0]]["handle"].strip()
            or not job_metadata[row[0]]["gap"].strip()
        )
    ]
    delivery_bodies = _load_pr_deliveries(db, missing_pr_deliveries)

    classified = [
        _classify_job(
            row, name, lane,
            submissions_dir=resolved_submissions,
            job_metadata=job_metadata,
            shared_submissions=shared_submissions,
            delivery_bodies=delivery_bodies,
        )
        for row, name, lane in eligible_rows
    ]

    # Deduplicate private bundles across fast and slow lanes while preserving the earliest
    # arrival position for a target that switches lanes across one or multiple dispatch cycles
    # (e.g. slow X#21 -> slow X#23 -> fast X#24 stays ahead of fast Y#22).
    saved_arrivals = persisted_states.get("bundle_arrivals")
    prior_bundle_arrivals = {}
    if isinstance(saved_arrivals, dict):
        for raw_key, raw_arr in saved_arrivals.items():
            if isinstance(raw_key, str) and type(raw_arr) is int and raw_arr > 0:
                prior_bundle_arrivals[raw_key] = raw_arr

    latest_bundle_by_target = {}
    earliest_bundle_arrival = {}
    cross_lane_promoted = set()
    for job in classified:
        if job.lane in ("fast", "slow_bundle") and job.dedup:
            key = (job.user, job.problem)
            current = latest_bundle_by_target.get(key)
            if current is None or job.job_id > current.job_id:
                latest_bundle_by_target[key] = job
            earliest = earliest_bundle_arrival.get(key)
            if earliest is None or job.job_id < earliest:
                earliest_bundle_arrival[key] = job.job_id
    for key, arr in list(earliest_bundle_arrival.items()):
        prior = prior_bundle_arrivals.get(f"{key[0]}\n{key[1]}")
        if prior is not None and prior < arr:
            earliest_bundle_arrival[key] = prior
            winner = latest_bundle_by_target[key]
            restored_lane = persisted_states.get(winner.lane)
            restored_orders = restored_lane.get("problem_orders") if isinstance(restored_lane, dict) else None
            user_orders = restored_orders.get(key[0]) if isinstance(restored_orders, dict) else None
            if not isinstance(user_orders, list) or key[1] not in user_orders:
                cross_lane_promoted.add((winner.lane, key))

    superseded_pairs = []
    lane_entries = {lane: [] for lane in LANE_ORDER}
    for job in classified:
        if job.lane in ("fast", "slow_bundle") and job.dedup:
            key = (job.user, job.problem)
            winner = latest_bundle_by_target[key]
            if winner.job_id != job.job_id:
                if winner.lane != job.lane:
                    cross_lane_promoted.add((winner.lane, key))
                superseded_pairs.append((job, winner))
                continue
            effective_order = earliest_bundle_arrival[key]
            lane_entries[job.lane].append((effective_order, job.job_id, job))
        else:
            lane_entries[job.lane].append((job.job_id, job.job_id, job))

    lane_arrivals = {lane: {} for lane in LANE_ORDER}
    for lane in LANE_ORDER:
        for eff_order, _, job in sorted(lane_entries[lane], key=lambda item: (item[0], item[1])):
            policy_problem_key = job.problem if job.dedup else f"{job.problem}#job:{job.job_id}"
            lane_arrivals[lane][(job.user, policy_problem_key)] = eff_order
            superseded = lane_policies[lane].enqueue(job)
            if superseded:
                superseded_pairs.extend((stale, job) for stale in superseded)
        policy = lane_policies[lane]
        if hasattr(policy, "promote_problem"):
            for promoted_lane, key in cross_lane_promoted:
                if promoted_lane != lane:
                    continue
                user_key, problem_key = key
                promoted_arrival = lane_arrivals[lane].get(key)
                if promoted_arrival is None:
                    continue
                later_problems = {
                    p for (u, p), arr in lane_arrivals[lane].items()
                    if u == user_key and p != problem_key and arr > promoted_arrival
                }
                if later_problems:
                    policy.promote_problem(user_key, problem_key, later_problems)

    active_bundle_arrivals = {
        f"{user}\n{problem}": arr for (user, problem), arr in earliest_bundle_arrival.items()
    }

    # Ensure tables and monotonic resurrection trigger outside write transactions, then atomically
    # commit SUPERSEDED markers together with all authoritative lane snapshots under BEGIN IMMEDIATE.
    _ensure_queue_state_table(db)
    ensure_superseded_table(db)
    with db:
        if not db.in_transaction:
            db.execute("BEGIN IMMEDIATE")
        _write_superseded_records(db, superseded_pairs)
        for lane in AUTHORITATIVE_LANES:
            _write_queue_state(db, lane, lane_policies[lane].snapshot_state())
        _write_queue_state(db, "bundle_arrivals", active_bundle_arrivals)

    for lane in LANE_ORDER:
        policy = lane_policies[lane]
        while not policy.is_empty() and _lane_has_capacity(lane, fast_inflight, slow_inflight):
            job = policy.peek_next()
            if job is None:
                break
            if prepare is not None and prepare(job.job_id, job.kind, job.sha, job.pr, job.name) is False:
                policy.skip_next()
                if lane in AUTHORITATIVE_LANES:
                    with db:
                        _write_queue_state(db, lane, policy.snapshot_state())
                continue
            claimed = 0
            superseded_concurrently = False
            arrival_key = f"{job.user}\n{job.problem}" if (lane in ("fast", "slow_bundle") and job.dedup) else None
            removed_arrival = None
            with db:
                if not db.in_transaction:
                    db.execute("BEGIN IMMEDIATE")
                newer = _find_newer_concurrent_job(
                    db, job,
                    job_names=job_names,
                    submissions_dir=resolved_submissions,
                    first_formal_job_id=first_formal_job_id,
                    formal_canary_pr=formal_canary_pr,
                )
                if newer is not None:
                    _write_superseded_records(db, [(job, newer)])
                    policy.skip_next()
                    if lane in AUTHORITATIVE_LANES:
                        _write_queue_state(db, lane, policy.snapshot_state())
                    superseded_concurrently = True
                else:
                    claimed = db.execute(
                        "INSERT OR IGNORE INTO jenkins_dispatches (job_id,jenkins_job) VALUES (?,?)",
                        (job.job_id, job.name),
                    ).rowcount
                    if claimed:
                        db.execute(
                            "INSERT OR REPLACE INTO jenkins_dispatch_times (job_id,dispatched_at) VALUES (?,?)",
                            (job.job_id, int(time.time())),
                        )
                        policy.pop_next()
                        if arrival_key is not None:
                            removed_arrival = active_bundle_arrivals.pop(arrival_key, None)
                            _write_queue_state(db, "bundle_arrivals", active_bundle_arrivals)
                        if lane in AUTHORITATIVE_LANES:
                            _write_queue_state(db, lane, policy.snapshot_state())
            if superseded_concurrently:
                continue
            if not claimed:
                policy.skip_next()
                if lane in AUTHORITATIVE_LANES:
                    with db:
                        _write_queue_state(db, lane, policy.snapshot_state())
                continue

            def _rollback_refused():
                # Jenkins explicitly refused the request. Preserve the user's turn for next cycle.
                policy.mark_refused(job)
                if lane in AUTHORITATIVE_LANES:
                    _write_queue_state(db, lane, policy.snapshot_state())
                if arrival_key is not None and removed_arrival is not None:
                    active_bundle_arrivals[arrival_key] = removed_arrival
                    _write_queue_state(db, "bundle_arrivals", active_bundle_arrivals)

            fast_inflight, slow_inflight = _enqueue_and_record(
                db, client,
                job_id=job.job_id, name=job.name, sha=job.sha, pr=job.pr, trigger=job.trigger, lane=lane,
                fast_inflight=fast_inflight, slow_inflight=slow_inflight,
                on_refusal=_rollback_refused,
            )


def collect(db, client):
    rows = db.execute("""SELECT d.job_id,d.jenkins_job,d.queue_id,d.build_number,t.dispatched_at
                         FROM jenkins_dispatches d
                         LEFT JOIN jenkins_dispatch_times t ON t.job_id=d.job_id
                         WHERE d.queue_id IS NOT NULL AND d.result IS NULL ORDER BY d.job_id""").fetchall()
    for job_id, name, queue, build, dispatched_at in rows:
        if build is None:
            try:
                item = client.queued(queue)
            except HTTPError as error:
                if error.code != 404:
                    raise
                # Jenkins expires queue items. Recover using the job's recorded queue ID.
                builds = client.get(f"{client.job_path(name)}/api/json?tree=builds[number,queueId]")["builds"]
                build = next((entry["number"] for entry in builds if entry["queueId"] == queue), None)
                if build is None:
                    if dispatched_at is not None and time.time() - dispatched_at > UNCONFIRMED_TTL:
                        # The queue item and its build are both gone; release the slot.
                        with db:
                            db.execute("UPDATE jenkins_dispatches SET result='ABORTED' WHERE job_id=?",
                                       (job_id,))
                    continue
            else:
                if item.get("cancelled"):
                    with db:
                        db.execute("UPDATE jenkins_dispatches SET result='CANCELLED' WHERE job_id=?",
                                   (job_id,))
                    continue
                if not item.get("executable"):
                    continue
                build = item["executable"]["number"]
            with db:
                db.execute("UPDATE jenkins_dispatches SET build_number=? WHERE job_id=?", (build, job_id))
        result = client.result(name, build)
        if result["queueId"] != queue:
            raise ValueError("Jenkins build does not match the recorded queue item")
        if result.get("result"):
            with db:
                db.execute("UPDATE jenkins_dispatches SET result=? WHERE job_id=?",
                           (result["result"], job_id))


def reconcile(db, client):
    with db:
        # Rows recorded before dispatch times existed start their expiry window now.
        db.execute("""INSERT OR IGNORE INTO jenkins_dispatch_times (job_id, dispatched_at)
                      SELECT job_id, ? FROM jenkins_dispatches WHERE queue_id IS NULL AND result IS NULL""",
                   (int(time.time()),))
    rows = db.execute("""SELECT d.job_id,d.jenkins_job,j.sha,j.pr,j.trigger,t.dispatched_at
                         FROM jenkins_dispatches d JOIN ci_jobs j ON j.id=d.job_id
                         LEFT JOIN jenkins_dispatch_times t ON t.job_id=d.job_id
                         WHERE d.queue_id IS NULL AND d.result IS NULL ORDER BY d.job_id""").fetchall()
    if not rows:
        return
    queued = client.get("/queue/api/json?tree=items[id,task[name],actions[parameters[name,value]]]")["items"]

    def matches(item, expected):
        params = {param["name"]: str(param["value"])
                  for action in item.get("actions", ()) if action
                  for param in action.get("parameters", ())}
        return all(params.get(key) == value for key, value in expected.items())

    for job_id, name, sha, pr, trigger, dispatched_at in rows:
        expected = {"CI_JOB_ID": str(job_id), "CI_HEAD": sha, "CI_PR": str(pr), "CI_TRIGGER": trigger}
        queues = {item["id"] for item in queued
                  if item.get("task", {}).get("name") == name and matches(item, expected)}
        builds = client.get(f"{client.job_path(name)}/api/json?tree=builds[number,queueId,actions[parameters[name,value]]]")["builds"]
        queues.update(item["queueId"] for item in builds if matches(item, expected))
        if len(queues) > 1:
            raise ValueError("Multiple Jenkins queue items match a single CI task")
        if queues:
            with db:
                db.execute("UPDATE jenkins_dispatches SET queue_id=? WHERE job_id=? AND queue_id IS NULL",
                           (queues.pop(), job_id))
        elif dispatched_at is not None and time.time() - dispatched_at > UNCONFIRMED_TTL:
            # Jenkins never confirmed this enqueue and holds no build for it; release the slot.
            with db:
                db.execute("""UPDATE jenkins_dispatches SET result='ABORTED'
                              WHERE job_id=? AND queue_id IS NULL AND result IS NULL""", (job_id,))
