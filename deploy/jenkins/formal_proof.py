"""Authorize a formal proof and durably record the kernel result."""

import hashlib
import inspect
import json
import logging
import os
import re
import subprocess
import time
from contextlib import ExitStack, contextmanager
from pathlib import Path
from threading import Lock, RLock, Semaphore

import failure_archive
import verify_proof
from desk_outbox import ACTIVE_HEARTBEAT_TTL, enqueue, initialize
from desk_verdict import (
    DeskRefused,
    authorize,
    precheck,
    report_diagnostic,
    report_kernel_verified,
    report_moderation,
)
from event_jobs import desk_run_id
from github_revision import REPO, StaleDelivery, pull_request
from prepare_proof import ProofRefused, prepare, prepare_bundle
from verify_proof import (
    ProofCancelled,
    ProofRejected,
    classify_kproof_rejection,
    grh_reached,
    is_kproof_limit_fallback,
    verify,
)

COMMENT_COMMAND = re.compile(r"/goldbach-check (L-[a-z0-9]+(?:-[a-z0-9]+)*)")
BUNDLE_TRIGGER = re.compile(r"bundle:(?:fast|slow):([0-9a-f]{40})(?::retry:[0-9]+)?")
SLOT_WAIT_POLL_SECONDS = 0.5


_TIMED_LOCK_TYPES = (Semaphore, type(Lock()), type(RLock()))


def _supports_timed_acquire(slot):
    if slot is None:
        return False
    if isinstance(slot, _TIMED_LOCK_TYPES):
        return True
    if not (hasattr(slot, "acquire") and hasattr(slot, "release")):
        return False
    try:
        sig = inspect.signature(slot.acquire)
    except (TypeError, ValueError):
        return False
    params = sig.parameters.values()
    has_var_kw = any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params)
    names = {
        p.name for p in params
        if p.kind in (inspect.Parameter.POSITIONAL_OR_KEYWORD, inspect.Parameter.KEYWORD_ONLY)
    }
    if not (has_var_kw or ({"blocking", "timeout"} <= names)):
        return False
    # Custom context managers keep their own __enter__/__exit__ semantics unless they explicitly
    # annotate acquire(...) -> bool, so a wrapper that discards acquire()'s return value (returning
    # None) neither bypasses a full lock nor consumes and leaks a permit when free.
    if hasattr(slot, "__enter__") and hasattr(slot, "__exit__"):
        return sig.return_annotation in (bool, "bool")
    return True


def _timed_acquire(slot, **kwargs):
    res = slot.acquire(**kwargs)
    if type(res) is not bool:
        raise TypeError(f"Timed slot guard {type(slot).__name__}.acquire() must return bool, got {type(res).__name__}")
    return res


@contextmanager
def _acquire_slots(*slots, cancelled=None, poll_interval=None):
    """Acquire verification slot guards without cross-pool hold-and-wait, remaining interruptible on cancel.

    Production BoundedSemaphore guards (and wrappers exposing acquire(blocking=..., timeout=...) -> bool
    plus release()) are acquired jointly by taking the first guard with a timeout and attempting non-blocking
    acquire on the remaining guards, immediately releasing on contention so waiting jobs never hold permits
    from another pool. Timed acquire strictly requires a bool return so guards that drop the outcome fail
    closed instead of bypassing a full pool or over-releasing. Context-manager-only or non-timed guards keep
    their own __enter__/__exit__ semantics.
    """
    if cancelled is not None and cancelled.is_set():
        raise ProofCancelled("Proof check superseded before acquiring verification slot")
    active = [s for s in slots if s is not None]
    if not active:
        yield
        return

    timed = [s for s in active if _supports_timed_acquire(s)]
    if len(timed) == len(active) and (cancelled is not None or len(active) > 1):
        timeout = SLOT_WAIT_POLL_SECONDS if poll_interval is None else poll_interval
        retry_delay = min(timeout, 0.1) if timeout > 0 else 0.01
        first, rest = active[0], active[1:]
        while True:
            if cancelled is not None and cancelled.is_set():
                raise ProofCancelled("Proof check superseded while waiting for verification slot")
            if not _timed_acquire(first, timeout=timeout):
                continue
            acquired = [first]
            try:
                if cancelled is not None and cancelled.is_set():
                    raise ProofCancelled("Proof check superseded while acquiring verification slot")
                got_all = True
                for other in rest:
                    if not _timed_acquire(other, blocking=False):
                        got_all = False
                        break
                    acquired.append(other)
                if not got_all:
                    for held in reversed(acquired):
                        held.release()
                    acquired.clear()
                    if cancelled is not None:
                        if cancelled.wait(retry_delay):
                            raise ProofCancelled("Proof check superseded while waiting for verification slot")
                    else:
                        time.sleep(retry_delay)
                    continue
                if cancelled is not None and cancelled.is_set():
                    raise ProofCancelled("Proof check superseded while acquiring verification slot")
                yield
                return
            finally:
                for held in reversed(acquired):
                    held.release()

    with ExitStack() as stack:
        ordered = [s for s in active if not _supports_timed_acquire(s)] + timed
        for slot in ordered:
            if cancelled is not None and cancelled.is_set():
                raise ProofCancelled("Proof check superseded before acquiring verification slot")
            if _supports_timed_acquire(slot) and (
                cancelled is not None or not (hasattr(slot, "__enter__") and hasattr(slot, "__exit__"))
            ):
                timeout = SLOT_WAIT_POLL_SECONDS if poll_interval is None else poll_interval
                while True:
                    if cancelled is not None and cancelled.is_set():
                        raise ProofCancelled("Proof check superseded while waiting for verification slot")
                    if _timed_acquire(slot, timeout=timeout):
                        stack.callback(slot.release)
                        break
            else:
                stack.enter_context(slot)
        if cancelled is not None and cancelled.is_set():
            raise ProofCancelled("Proof check superseded while acquiring verification slot")
        yield


def _is_shared_bundle(db, job_id, head, ticket):
    """Single source of truth for shared-reward bundles across ticket.json, reward_intake, and ci_job_metadata."""
    if bool(ticket.get("shared_rewards")):
        return True
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
    if "reward_intake" in tables and db.execute(
        "SELECT 1 FROM reward_intake WHERE submission=? AND shared=1 LIMIT 1",
        (head,),
    ).fetchone() is not None:
        return True
    if "ci_job_metadata" in tables:
        cols = {row[1] for row in db.execute("PRAGMA table_info(ci_job_metadata)").fetchall()}
        if "shared" in cols and db.execute(
            "SELECT 1 FROM ci_job_metadata WHERE job_id=? AND shared=1 LIMIT 1",
            (job_id,),
        ).fetchone() is not None:
            return True
    return False


TERMINAL_NON_SUCCESS_RESULTS = ("FAILURE", "ABORTED", "CANCELLED", "UNSTABLE", "NOT_BUILT", "SUPERSEDED")


def _bundle_has_other_consumer(db, job_id, head):
    """Return True if submissions/<head> still has another live, queued, publishable, or retryable consumer.

    Another authoritative private ci_jobs row is treated as finished (no longer consuming submissions/<head>)
    once it has no fresh runner heartbeat, its Jenkins result (if collected) is a terminal non-SUCCESS state,
    and it is definitively settled in the CI DB (in proof_refusals, SUPERSEDED without a run, or desk_outbox
    holds REJECTED / delivered ERROR). Any ACCEPTED verdict or undelivered shared ERROR in desk_outbox for
    head also keeps submissions/<head> protected.
    """
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
    if "ci_jobs" not in tables:
        return False

    have_shared = (
        "reward_intake" in tables
        and db.execute(
            "SELECT 1 FROM reward_intake WHERE submission = ? AND shared = 1 LIMIT 1",
            (head,),
        ).fetchone() is not None
    )
    have_outbox = {"desk_runs", "desk_outbox"} <= tables
    if have_outbox and db.execute(
        """SELECT 1 FROM ci_jobs j
           JOIN desk_runs r ON r.job_id = j.id
           JOIN desk_outbox o ON o.run = r.run_id AND o.attempt = 1
           WHERE j.kind = 'authoritative' AND j.pr = 0 AND j.sha = ?
             AND (json_extract(CAST(o.payload AS TEXT), '$.verdict') = 'ACCEPTED'
                  OR (? AND o.delivered = 0 AND json_extract(CAST(o.payload AS TEXT), '$.verdict') = 'ERROR'))
           LIMIT 1""",
        (head, 1 if have_shared else 0),
    ).fetchone() is not None:
        return True

    other_ids = [
        row[0] for row in db.execute(
            "SELECT id FROM ci_jobs WHERE id != ? AND kind = 'authoritative' AND pr = 0 AND sha = ?",
            (job_id, head),
        ).fetchall()
    ]
    if not other_ids:
        return False

    have_active = "active_formal_jobs" in tables
    have_refusals = "proof_refusals" in tables
    have_dispatches = "jenkins_dispatches" in tables
    cutoff = int(time.time()) - ACTIVE_HEARTBEAT_TTL

    for other_id in other_ids:
        if have_active and db.execute(
            "SELECT 1 FROM active_formal_jobs WHERE job_id = ? AND heartbeat_at > ? LIMIT 1",
            (other_id, cutoff),
        ).fetchone() is not None:
            return True
        disp_result = None
        if have_dispatches:
            disp = db.execute(
                "SELECT result FROM jenkins_dispatches WHERE job_id = ?",
                (other_id,),
            ).fetchone()
            if disp is not None:
                disp_result = disp[0]
            if disp_result is not None and disp_result not in TERMINAL_NON_SUCCESS_RESULTS:
                return True
        if have_refusals and db.execute(
            "SELECT 1 FROM proof_refusals WHERE job_id = ? LIMIT 1",
            (other_id,),
        ).fetchone() is not None:
            continue
        if have_outbox:
            outbox_row = db.execute(
                """SELECT json_extract(CAST(o.payload AS TEXT), '$.verdict'), o.delivered
                   FROM desk_runs r
                   JOIN desk_outbox o ON o.run = r.run_id AND o.attempt = 1
                   WHERE r.job_id = ?""",
                (other_id,),
            ).fetchone()
            if outbox_row is not None:
                verdict, delivered = outbox_row
                if verdict == "REJECTED" or (verdict == "ERROR" and delivered == 1):
                    continue
        if disp_result == "SUPERSEDED" and (
            "desk_runs" not in tables
            or db.execute("SELECT 1 FROM desk_runs WHERE job_id = ? LIMIT 1", (other_id,)).fetchone() is None
        ):
            continue
        return True
    return False


def _remove_bundle_if_unused(db, job_id, head, bundle_dir):
    """Atomically check bundle ownership under SQLite write lock before removing submissions/<head>."""
    if getattr(db, "in_transaction", False):
        if not _bundle_has_other_consumer(db, job_id, head):
            failure_archive.remove_bundle(bundle_dir)
        return
    db.execute("BEGIN IMMEDIATE")
    try:
        if not _bundle_has_other_consumer(db, job_id, head):
            failure_archive.remove_bundle(bundle_dir)
    except BaseException:
        if getattr(db, "in_transaction", False):
            db.rollback()
        raise
    else:
        if getattr(db, "in_transaction", False):
            db.commit()


def _unlink_work_kproof(work):
    try:
        (work / "proof.kproof").unlink(missing_ok=True)
    except OSError:
        logging.warning("Could not remove temporary work kproof in %s", work, exc_info=True)


def _cleanup_after_verdict(db, job_id, head, bundle_dir, *, verdict, is_shared):
    """Best-effort post-verdict cleanup that never overrides an already-persisted verdict."""
    try:
        if verdict == "ACCEPTED":
            if not is_shared:
                (bundle_dir / "proof.kproof").unlink(missing_ok=True)
        elif verdict == "REJECTED":
            _remove_bundle_if_unused(db, job_id, head, bundle_dir)
    except Exception:
        logging.warning("Best-effort cleanup after %s verdict failed for %s", verdict, head, exc_info=True)


def _notify_bundle(on_bundle, handle, gap, head, *, kind, module, statement_sha256, shared, job_id):
    if on_bundle is None or shared:
        return
    kw = {
        "kind": kind,
        "module": module,
        "statement_sha256": statement_sha256,
        "shared": False,
        "job_id": job_id,
    }
    try:
        sig = inspect.signature(on_bundle)
        params = sig.parameters.values()
        if not any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params):
            names = {
                p.name for p in params
                if p.kind in (inspect.Parameter.POSITIONAL_OR_KEYWORD, inspect.Parameter.KEYWORD_ONLY)
            }
            kw = {k: v for k, v in kw.items() if k in names}
    except (TypeError, ValueError):
        kw = {}
    on_bundle(handle, gap, head, **kw)


def source_verify(*args, **kwargs):
    # Existing executors can replace the legacy hook. An explicitly selected
    # source engine must own this job and its receipt on the selected node.
    if os.environ.get("GOLDBACH_SOURCE_JUDGE", "checklemma") == "checklemma":
        return verify(*args, **kwargs)
    return verify_proof.verify(*args, **kwargs)


BYPASSED_GUARD_PATTERNS = (
    re.compile(r'^line \d+: ".*" is not allowed in a proof file\b'),
    re.compile(r'^line \d+: the word "import" after the import lines\b'),
    re.compile(r"^the file holds (?:control|invisible|no theorem|a NUL byte)\b"),
    re.compile(r"^the file is not UTF-8 text\b"),
)


def is_bypassed_local_guard(reason):
    text = str(reason or "").strip()
    return any(pattern.search(text) for pattern in BYPASSED_GUARD_PATTERNS)


def _safe_desk_call(fn, *args, **kwargs):
    try:
        return fn(*args, **kwargs)
    except Exception:
        logging.warning("Auxiliary Desk callback failed", exc_info=True)
        return None


def record_refusal(db, job_id, reason):
    failure_archive.note("refused", reason=failure_archive.private_text(reason))
    with db:
        db.execute("""CREATE TABLE IF NOT EXISTS proof_refusals (
            job_id INTEGER PRIMARY KEY, reason TEXT NOT NULL
        )""")
        db.execute("INSERT OR IGNORE INTO proof_refusals VALUES (?, ?)", (job_id, str(reason)))


def _judge_bundle(db, job_id, run_id, head, work, base, toolchain, ownership_check, *,
                  desk_url, secret, submissions_dir, kproof_worker, slow_slots,
                  throttled_slots, on_container, cancelled, grh_slots=None, on_bundle=None):
    bundle_dir = Path(submissions_dir) / head
    if not bundle_dir.is_dir():
        reason = f"Missing private submission bundle directory for {head}"
        record_refusal(db, job_id, reason)
        raise ProofRefused(reason)
    ticket = json.loads((bundle_dir / "ticket.json").read_text(encoding="utf-8"))
    handle = ticket["handle"]
    github_uid = ticket.get("github_uid")
    gap_hint = ticket["gap"]
    if ticket.get("shared_rewards") is True and desk_url:
        from event_jobs import deliver_reward_receipt
        from desk_verdict import signed_request
        deliver_reward_receipt(db, job_id, lambda action, payload: signed_request(
            desk_url.rstrip("/") + "/" + action, secret, json.dumps(payload).encode()))

    if desk_url:
        try:
            precheck(desk_url, secret, pr=0, head=head, handle=handle, gap=gap_hint, run_id=run_id)
        except DeskRefused as error:
            reason = f"Task desk refused authorization: {error}"
            record_refusal(db, job_id, reason)
            _safe_desk_call(report_diagnostic, desk_url, secret, gap=gap_hint, head=head, diagnostic=reason)
            _remove_bundle_if_unused(db, job_id, head, bundle_dir)
            raise ProofRefused(reason) from None

    try:
        file = prepare_bundle(bundle_dir, base, work)
        failure_archive.prepared(work)
    except ProofRefused as error:
        reason = str(error)
        record_refusal(db, job_id, reason)
        if desk_url:
            if is_bypassed_local_guard(reason):
                _safe_desk_call(
                    report_moderation, desk_url, secret,
                    kind="tamper", handle=handle, github_uid=github_uid,
                    gap=gap_hint, head=head, detail=f"Guard violation in private bundle: {reason}",
                )
            else:
                _safe_desk_call(
                    report_diagnostic, desk_url, secret,
                    gap=gap_hint, head=head, diagnostic=f"REFUSED: {reason}",
                )
        _remove_bundle_if_unused(db, job_id, head, bundle_dir)
        raise

    gap = (work / "gap.id").read_text().strip()
    statement = (work / "statement.txt").read_bytes()
    kind = (work / "task.kind").read_text().strip()
    module = (work / "pr.module").read_text().strip()
    try:
        authorize(desk_url, secret, pr=0, head=head, handle=handle, gap=gap,
                  run_id=run_id, statement=statement, kind=kind, module=module)
    except DeskRefused as error:
        reason = f"Task desk refused authorization: {error}"
        record_refusal(db, job_id, reason)
        if desk_url:
            _safe_desk_call(
                report_diagnostic, desk_url, secret,
                gap=gap, head=head, run_id=run_id, diagnostic=reason,
            )
        _remove_bundle_if_unused(db, job_id, head, bundle_dir)
        raise ProofRefused(reason) from None

    is_shared = _is_shared_bundle(db, job_id, head, ticket)
    _notify_bundle(
        on_bundle,
        handle,
        gap,
        head,
        kind=kind,
        module=module,
        statement_sha256=hashlib.sha256(statement).hexdigest(),
        shared=is_shared,
        job_id=job_id,
    )
    if cancelled is not None and cancelled.is_set():
        # ProofCancelled records a non-terminal ERROR (leaving the Desk lease re-authorizable,
        # and receive-webhook reuses an existing submissions/<head> directory), so leave the
        # original bundle directory intact and remove only this run's temporary working copy.
        _unlink_work_kproof(work)
        raise ProofCancelled("Proof check superseded by a newer submission")

    stage1_passed = False
    fast_track = False
    throttled = bool(ticket.get("throttled"))
    has_kproof = ticket.get("v") != 2 and (work / "proof.kproof").is_file()
    failure_archive.note("kproof", present=has_kproof, enabled=kproof_worker is not None)
    if has_kproof and kproof_worker is not None:
        kproof_fallback = False
        try:
            kproof_worker.verify_kproof(file, work, base / "lean", toolchain, ownership_check)
        except ProofRejected as err:
            reason = str(err)
            if is_kproof_limit_fallback(reason):
                failure_archive.note("kproof_fallback", reason=failure_archive.private_text(reason))
                logging.warning(
                    "Stage-1 KProof hit decoder limit for %s (%s); falling back to clean-room source verification: %s",
                    module, head[:12], reason,
                )
                kproof_fallback = True
            else:
                failure_archive.rejected("kproof", err)
                if desk_url:
                    if classify_kproof_rejection(reason) == "tamper":
                        _safe_desk_call(
                            report_moderation, desk_url, secret,
                            kind="tamper", handle=handle, github_uid=github_uid,
                            run_id=run_id, gap=gap, head=head, detail=reason,
                        )
                    else:
                        _safe_desk_call(
                            report_diagnostic, desk_url, secret,
                            gap=gap, head=head, run_id=run_id, diagnostic=reason,
                        )
                enqueue(db, {"lemma_id": gap, "kind": kind, "module": module, "head_sha": head,
                             "verdict": "REJECTED", "manifest": None, "run_id": run_id, "run_attempt": 1})
                _cleanup_after_verdict(db, job_id, head, bundle_dir, verdict="REJECTED", is_shared=is_shared)
                return run_id
        finally:
            _unlink_work_kproof(work)

        if not kproof_fallback:
            stage1_passed = True
            failure_archive.note("kproof_passed")
            if desk_url:
                kv = _safe_desk_call(report_kernel_verified, desk_url, secret, run_id=run_id, gap=gap, head=head)
                if isinstance(kv, dict) and kv.get("throttled"):
                    throttled = True
            fast_track = not throttled
    else:
        _unlink_work_kproof(work)

    if fast_track:
        slot_guard = None
    elif throttled and throttled_slots is not None:
        slot_guard = throttled_slots
    elif slow_slots is not None:
        slot_guard = slow_slots
    else:
        slot_guard = None
    grh_guard = grh_slots if (grh_slots is not None and grh_reached(work)) else None
    # Acquire required verification slots jointly without holding one semaphore while waiting on another,
    # and wake promptly when superseded cancellation fires.
    with _acquire_slots(grh_guard, slot_guard, cancelled=cancelled):
        try:
            manifest = source_verify(file, work, base / "lean", toolchain, ownership_check,
                              on_container=on_container, cancelled=cancelled)
        except ProofRejected as err:
            verdict, manifest = "REJECTED", None
            failure_archive.rejected("source", err)
            reason = str(err)
            if desk_url:
                if stage1_passed:
                    is_resource = (
                        reason.startswith("REJECTED (timeout):")
                        or reason.startswith("REJECTED (memory):")
                        or reason.startswith("REJECTED (fsize):")
                        or reason.startswith("REJECTED (compiler-abort):")
                    )
                    if is_resource:
                        mod = _safe_desk_call(
                            report_moderation, desk_url, secret,
                            kind="stage2_resource_limit", handle=handle, github_uid=github_uid,
                            run_id=run_id, gap=gap, head=head,
                            detail=f"{reason} (Stage-1 KProof passed, Stage-2 clean-room limit exceeded)",
                        )
                        if isinstance(mod, dict):
                            note = f"{reason}\nModeration: strike {mod.get('strikes')}/5 ({mod.get('action')})."
                            _safe_desk_call(
                                report_diagnostic, desk_url, secret,
                                gap=gap, head=head, run_id=run_id, diagnostic=note,
                            )
                    else:
                        _safe_desk_call(
                            report_moderation, desk_url, secret,
                            kind="tamper", handle=handle, github_uid=github_uid,
                            run_id=run_id, gap=gap, head=head,
                            detail=f"Source/KProof mismatch: Stage-1 passed but Stage-2 failed with: {reason}",
                        )
                else:
                    _safe_desk_call(
                        report_diagnostic, desk_url, secret,
                        gap=gap, head=head, run_id=run_id, diagnostic=reason,
                    )
        except (ValueError, OSError, subprocess.SubprocessError) as err:
            if desk_url:
                detail = getattr(err, "private_diagnostic", None) or type(err).__name__
                _safe_desk_call(
                    report_diagnostic, desk_url, secret,
                    gap=gap, head=head, run_id=run_id,
                    diagnostic=(
                        f"INFRASTRUCTURE ERROR: clean-room verification did not complete "
                        f"({detail}); no strike was recorded."
                    ),
                )
            raise
        else:
            verdict = "ACCEPTED"
            if desk_url:
                _safe_desk_call(
                    report_diagnostic, desk_url, secret,
                    gap=gap, head=head, run_id=run_id,
                    diagnostic="ACCEPTED: authoritative clean-room Lean verification succeeded; publishing to main.",
                )

    enqueue(db, {"lemma_id": gap, "kind": kind, "module": module, "head_sha": head,
                 "verdict": verdict, "manifest": manifest, "run_id": run_id, "run_attempt": 1})
    _cleanup_after_verdict(db, job_id, head, bundle_dir, verdict=verdict, is_shared=is_shared)
    return run_id


def judge(db, app, job_id, work, base, toolchain, ownership_check, *, desk_url, secret,
          on_revision=None, on_container=None, cancelled=None,
          submissions_dir=None, kproof_worker=None, slow_slots=None, throttled_slots=None,
          grh_slots=None, on_bundle=None):
    row = db.execute(
        "SELECT sha,pr,trigger FROM ci_jobs WHERE id=? AND kind='authoritative'", (job_id,),
    ).fetchone()
    if row is None:
        raise ValueError("Expected a queued authoritative job")
    head, pr, trigger = row

    run_id = desk_run_id(db, job_id)
    initialize(db)
    previous = db.execute(
        "SELECT delivered FROM desk_outbox WHERE run=? AND attempt=1", (run_id,),
    ).fetchone()
    if previous is not None:
        return run_id

    bundle_match = BUNDLE_TRIGGER.fullmatch(trigger or "")
    if pr == 0 and bundle_match is not None:
        if bundle_match.group(1) != head:
            raise ValueError("Bundle trigger submission ID does not match job head")
        resolved_submissions = submissions_dir or os.environ.get("GOLDBACH_SUBMISSIONS_DIR")
        if not resolved_submissions:
            raise ValueError("Private bundle submission directory is not configured")
        return _judge_bundle(
            db, job_id, run_id, head, work, base, toolchain, ownership_check,
            desk_url=desk_url, secret=secret, submissions_dir=resolved_submissions,
            kproof_worker=kproof_worker, slow_slots=slow_slots,
            throttled_slots=throttled_slots,
            on_container=on_container, cancelled=cancelled,
            grh_slots=grh_slots, on_bundle=on_bundle,
        )

    if not trigger.isascii() or not trigger.isdecimal() or int(trigger) < 1:
        raise ValueError("Expected a GitHub comment ID")

    comment = None
    if app is not None and desk_url:
        comment = app.request("GET", f"{REPO}/issues/comments/{trigger}")
        initial_pull = pull_request(app, pr)
        if initial_pull["state"] == "open" and initial_pull["head"]["sha"] != head:
            if on_revision is not None:
                on_revision(pr, initial_pull["head"]["sha"])
            raise StaleDelivery("The PR revision changed before desk authorization")
        if initial_pull["state"] != "open":
            raise StaleDelivery("The PR revision changed before desk authorization")
        initial_handle = initial_pull["user"]["login"]
        command_match = COMMENT_COMMAND.fullmatch((comment.get("body") or "").strip())
        if (comment["issue_url"] != f"https://api.github.com{REPO}/issues/{pr}"
                or comment["user"]["type"] != "User"
                or comment["user"]["login"].casefold() != initial_handle.casefold()
                or command_match is None):
            raise StaleDelivery("The PR author did not authorize this proof and gap")
        if on_revision is not None:
            on_revision(pr, head)
        try:
            precheck(desk_url, secret, pr=pr, head=head, handle=initial_handle,
                     gap=command_match.group(1), run_id=run_id)
        except DeskRefused as error:
            reason = f"Task desk refused authorization: {error}"
            record_refusal(db, job_id, reason)
            raise ProofRefused(reason) from None

    try:
        file = prepare(app, pr, head, base, work)
        failure_archive.prepared(work)
    except ProofRefused as error:
        record_refusal(db, job_id, str(error))
        raise
    gap = (work / "gap.id").read_text().strip()
    statement = (work / "statement.txt").read_bytes()
    prepared_base = json.loads((work / "pr.json").read_text(encoding="utf-8"))["base"]
    if comment is None:
        comment = app.request("GET", f"{REPO}/issues/comments/{trigger}")
    pull = pull_request(app, pr)
    current_base = pull["base"]
    if (pull["state"] != "open" or pull["head"]["sha"] != head
            or any(current_base[field] != prepared_base[field] for field in ("sha", "ref"))
            or current_base["repo"]["full_name"] != prepared_base["repo"]["full_name"]):
        if pull["state"] == "open" and pull["head"]["sha"] != head and on_revision is not None:
            on_revision(pr, pull["head"]["sha"])
        raise StaleDelivery("The PR revision changed before desk authorization")
    handle = pull["user"]["login"]
    if (comment["issue_url"] != f"https://api.github.com{REPO}/issues/{pr}"
            or comment["user"]["type"] != "User"
            or comment["user"]["login"].casefold() != handle.casefold()
            or comment["body"].strip() != f"/goldbach-check {gap}"):
        raise StaleDelivery("The PR author did not authorize this proof and gap")
    kind = (work / "task.kind").read_text().strip()
    module = (work / "pr.module").read_text().strip()
    try:
        authorize(desk_url, secret, pr=pr, head=head, handle=handle, gap=gap,
                  run_id=run_id, statement=statement, kind=kind, module=module)
    except DeskRefused as error:
        reason = f"Task desk refused authorization: {error}"
        record_refusal(db, job_id, reason)
        raise ProofRefused(reason) from None
    slot_guard = slow_slots
    grh_guard = grh_slots if (grh_slots is not None and grh_reached(work)) else None
    with _acquire_slots(grh_guard, slot_guard, cancelled=cancelled):
        try:
            manifest = source_verify(file, work, base / "lean", toolchain, ownership_check,
                              on_container=on_container, cancelled=cancelled)
        except ProofRejected as err:
            failure_archive.rejected("source", err)
            verdict, manifest = "REJECTED", None
        else:
            verdict = "ACCEPTED"
    enqueue(db, {"lemma_id": gap, "kind": kind, "module": module, "head_sha": head,
                 "verdict": verdict, "manifest": manifest, "run_id": run_id, "run_attempt": 1})
    return run_id
