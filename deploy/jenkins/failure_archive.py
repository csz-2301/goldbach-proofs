"""Keep private evidence of unsuccessful authoritative jobs on the CI host."""
import hashlib
import json
import logging
import os
import re
import shutil
import stat
import subprocess
import tempfile
import time
from contextlib import contextmanager
from contextvars import ContextVar
from datetime import datetime, timedelta, timezone
from pathlib import Path

from prepare_proof import canonical_manifest, validate_manifest

CURRENT = ContextVar("formal_failure_evidence", default=None)
LOCAL_TIME = timezone(timedelta(hours=8))
MAX_SOURCE = 2 * 1024 * 1024
TICKET_FIELDS = ("problem", "gap", "kind", "module", "file", "statement", "imports", "handle", "github_uid",
                 "source_sha256", "statement_sha256", "kproof_sha256", "shared_rewards", "throttled")
TERMINAL = ("FAILURE", "ABORTED", "CANCELLED", "UNSTABLE", "NOT_BUILT", "SUCCESS")
LOG = logging.getLogger(__name__)


def stamp(t):
    return datetime.fromtimestamp(t, LOCAL_TIME).isoformat(timespec="seconds")


def private_dir(path):
    path.mkdir(mode=0o700, exist_ok=True)
    info = path.lstat()
    if not stat.S_ISDIR(info.st_mode) or info.st_mode & 0o077 or info.st_uid != os.geteuid():
        raise PermissionError(f"Expected a private archive directory owned by the service: {path}")
    return path


def sync_dir(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
            os.replace(temp, path)
            sync_dir(path.parent)
        finally:
            temp.unlink(missing_ok=True)


def save(path, obj):
    atomic(path, (json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode())


def source_bytes(path):
    # Reject links and special files before reading user-controlled paths.
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as f:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_size > MAX_SOURCE:
            raise ValueError("Source is not a regular file within the intake size limit")
        data = f.read(MAX_SOURCE + 1)
        if len(data) > MAX_SOURCE:
            raise ValueError("Source exceeds the intake size limit")
        return data


def private_text(value):
    if isinstance(value, bytes):
        value = value.decode("utf-8", errors="replace")
    text = str(value or "")[-16000:]
    text = re.sub(r"(?i)(?:bearer|basic)\s+[A-Za-z0-9+_./=:-]+", "[credential removed]", text)
    text = re.sub(r"(?:github_pat_|gh[pousr]_)[A-Za-z0-9_]+", "[credential removed]", text)
    text = re.sub(r"(https?://)[^\s/@]+:[^\s/@]+@", r"\1[credential removed]@", text)
    return "".join(c for c in text if c.isprintable() or c in "\n\t")


def diagnostic(error):
    if isinstance(error, (subprocess.CalledProcessError, subprocess.TimeoutExpired)):
        # The command can contain an authenticated remote or request headers.
        detail = f"process exit {error.returncode}" if hasattr(error, "returncode") else "process deadline expired"
        detail += "\n" + private_text(error.stderr or error.stdout)
    else:
        detail = getattr(error, "private_diagnostic", None) or str(error)
    return {"type": type(error).__name__, "reason": private_text(detail)}


def archived_action(operation, *args):
    try:
        return operation(*args)
    except Exception:
        # Failure to collect evidence must never change a participant's verification or callbacks.
        LOG.exception("Could not record local CI failure evidence")
        return None


class Evidence:
    def __init__(self, root, job, pr, head):
        self.path = root / ".pending" / str(job)
        self.job = job
        self.original_saved = False
        self.data = {"schema": 1, "job_id": job, "pr": pr, "head": head, "started_at": stamp(time.time())}

    def persist(self):
        save(self.path / "context.json", self.data)

    def open(self, root, base, toolchain, bundle):
        private_dir(root)
        private_dir(self.path.parent)
        private_dir(self.path)
        self.data.update(snapshot=str(base), toolchain=str(toolchain),
                         source_judge=os.environ.get("GOLDBACH_SOURCE_JUDGE", "checklemma"))
        if bundle:
            self.from_bundle(bundle)
        marker = base / "lean/.leck-authority.json"
        if marker.is_file():
            authority = json.loads(marker.read_bytes())
            self.data["authority"] = {k: authority[k] for k in ("bundle", "generation", "foundation") if k in authority}
        if os.environ.get("GOLDBACH_LECK_BUNDLE"):
            release = Path(os.environ["GOLDBACH_LECK_BUNDLE"]) / "bundle.json"
            if release.is_file():
                engine = json.loads(release.read_bytes())["engine"]
                self.data["leck"] = {k: engine[k] for k in ("version", "lean_commit", "image") if k in engine}
        self.persist()

    def copy_original(self, path):
        if self.original_saved:
            return
        if path.is_symlink():
            self.data["source_note"] = "The source path was a symbolic link."
            return
        if not path.is_file():
            return
        try:
            data = source_bytes(path)
        except ValueError as exc:
            self.data["source_note"] = str(exc)
            return
        atomic(self.path / "proof.lean", data)
        self.data["source_sha256"] = hashlib.sha256(data).hexdigest()
        self.data["source_bytes"] = len(data)
        self.original_saved = True
        self.persist()

    def from_bundle(self, bundle):
        if bundle.is_symlink() or not bundle.is_dir():
            return
        self.copy_original(bundle / "proof.lean")
        ticket_path = bundle / "ticket.json"
        if ticket_path.is_file() and not ticket_path.is_symlink():
            try:
                ticket = json.loads(ticket_path.read_bytes())
                self.data["task"] = {k: ticket[k] for k in TICKET_FIELDS if k in ticket}
                if ticket.get("v") == 2:
                    self.data["task"]["v"] = 2
                    raw = source_bytes(bundle / "manifest.json")
                    files = json.loads(raw)
                    validate_manifest(files, ticket["file"])
                    actual = []
                    for item in files:
                        path = item["path"]
                        data = source_bytes(bundle / path)
                        target = self.path / path
                        for parent in reversed(target.parents):
                            if self.path in parent.parents:
                                private_dir(parent)
                        atomic(target, data)
                        actual.append({"path": path, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()})
                    self.data["source_sha256"] = hashlib.sha256(canonical_manifest(actual)).hexdigest()
                    self.data["source_bytes"] = sum(item["bytes"] for item in actual)
                    self.persist()
                    atomic(self.path / "manifest.json", raw)
                    self.original_saved = True
            except (ValueError, TypeError):
                self.data["ticket_note"] = "Intake metadata could not be decoded"
        self.persist()

    def prepared(self, work):
        if self.data.get("task", {}).get("v") != 2:
            self.copy_original(work / "proof.lean")
        task = self.data.setdefault("task", {})
        for key, filename in (("gap", "gap.id"), ("module", "pr.module"), ("kind", "task.kind"),
                              ("file", "pr.file"), ("statement", "statement.txt")):
            path = work / filename
            if path.is_file() and not path.is_symlink():
                data = source_bytes(path)
                if key == "statement":
                    task[key] = data.decode("utf-8")
                    self.data["prepared_statement_sha256"] = hashlib.sha256(data).hexdigest()
                else:
                    task[key] = data.decode("utf-8").strip()
        self.persist()

    def event(self, stage, fields):
        line = json.dumps({"at": stamp(time.time()), "stage": stage, **fields}, ensure_ascii=False)
        fd = os.open(self.path / "events.jsonl", os.O_WRONLY | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "a", encoding="utf8") as f:
            f.write(line + "\n")

    def end(self, fields):
        self.data.update(fields, finished_at=stamp(time.time()))
        self.persist()


def note(stage, **fields):
    if evidence := CURRENT.get():
        archived_action(evidence.event, stage, fields)


def compile_attempt(run, source, threads, seconds, tstack_kib):
    if CURRENT.get() is None:
        return run(threads, seconds)
    started = time.monotonic()
    note("compile_start", source=str(source), threads=threads, seconds=seconds, tstack_kib=tstack_kib)
    result, oom = run(threads, seconds)
    note("compile_exit", source=str(source), threads=threads, exit=result.returncode,
         oom_killed=oom if threads == 16 else None, elapsed=round(time.monotonic() - started, 3),
         diagnostic=private_text(result.stdout) if result.returncode else "")
    return result, oom


def prepared(work):
    if evidence := CURRENT.get():
        archived_action(evidence.prepared, work)


def rejected(stage, error):
    if evidence := CURRENT.get():
        archived_action(evidence.end, {**diagnostic(error), "rejection_stage": stage})


def remove_bundle(path):
    evidence = CURRENT.get()
    if evidence is None or evidence.original_saved:
        shutil.rmtree(path, ignore_errors=True)
    else:
        LOG.error("Keeping original bundle for job %s until it can be archived", evidence.job)


def setup(db):
    with db:
        db.execute("""CREATE TABLE IF NOT EXISTS failure_archive_queue (
                   job_id INTEGER PRIMARY KEY, observed_at INTEGER NOT NULL, done INTEGER NOT NULL DEFAULT 0)""")
        db.execute("CREATE INDEX IF NOT EXISTS failure_archive_pending ON failure_archive_queue(job_id) WHERE done=0")
        if not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='jenkins_dispatches'").fetchone():
            return
        # Also cover a runner killed between writing its source and reporting a verdict,
        # and a dispatch cancelled before a runner was assigned. The normal dispatcher owns this table.
        for suffix, event in (("insert", "INSERT"), ("result", "UPDATE OF result")):
            db.execute(f"""CREATE TRIGGER IF NOT EXISTS queue_failure_archive_{suffix}
                AFTER {event} ON jenkins_dispatches WHEN NEW.result IN {TERMINAL}
                AND EXISTS(SELECT 1 FROM ci_jobs WHERE id=NEW.job_id AND kind='authoritative')
                BEGIN INSERT OR IGNORE INTO failure_archive_queue(job_id,observed_at)
                      VALUES(NEW.job_id,unixepoch()); END""")


def queue(db, job):
    setup(db)
    with db:
        db.execute("INSERT OR IGNORE INTO failure_archive_queue(job_id,observed_at) VALUES(?,?)",
                   (job, int(time.time())))


def bundle_path(submissions, pr, head):
    if submissions and pr == 0 and re.fullmatch(r"[0-9a-f]{40}", head):
        return Path(submissions) / head
    return None


@contextmanager
def capture(db, job, pr, head, work, base, toolchain, submissions):
    location = os.environ.get("GOLDBACH_FAILURE_ARCHIVE")
    if not location:
        yield
        return
    root = Path(location)
    evidence = Evidence(root, job, pr, head)
    archived_action(setup, db)
    archived_action(evidence.open, root, base, toolchain, bundle_path(submissions, pr, head))
    token = CURRENT.set(evidence)
    fields = {}
    try:
        yield
    except Exception as exc:
        fields = diagnostic(exc)
        raise
    finally:
        archived_action(evidence.prepared, work)
        archived_action(evidence.end, fields)
        CURRENT.reset(token)
        archived_action(queue, db, job)


def finalize(db, root, submissions, job, observed, tables):
    row = db.execute("SELECT pr,sha FROM ci_jobs WHERE id=? AND kind='authoritative'", (job,)).fetchone()
    if row is None:
        return True
    if "active_formal_jobs" in tables and db.execute(
            "SELECT 1 FROM active_formal_jobs WHERE job_id=? AND heartbeat_at>?", (job, time.time()-120)).fetchone():
        return False
    pr, head = row
    run_row = db.execute("SELECT run_id FROM desk_runs WHERE job_id=?", (job,)).fetchone()
    run = run_row[0] if run_row else None
    receipt = db.execute("SELECT payload FROM desk_outbox WHERE run=? AND attempt=1", (run,)).fetchone() if run else None
    payload = json.loads(receipt[0]) if receipt else {}
    refusal = db.execute("SELECT reason FROM proof_refusals WHERE job_id=?", (job,)).fetchone() if "proof_refusals" in tables else None
    dispatch = (db.execute("SELECT build_number,result FROM jenkins_dispatches WHERE job_id=?", (job,)).fetchone()
                if "jenkins_dispatches" in tables else None)
    build, result = dispatch or (None, None)
    pending = private_dir(root / ".pending") / str(job)
    outcome = payload.get("verdict") or ("REFUSED" if refusal else None)
    if result == "SUPERSEDED" and not outcome and run is None:
        if pending.is_dir():
            shutil.rmtree(pending)
        return True
    if result not in TERMINAL and (dispatch or not outcome):
        return False
    if outcome == "ACCEPTED" or (not outcome and not run and result == "SUCCESS"):
        if pending.is_dir():
            shutil.rmtree(pending)
        return True
    hour = datetime.fromtimestamp(observed, LOCAL_TIME)
    dest = private_dir(private_dir(root / hour.strftime("%Y-%m-%d")) / hour.strftime("%H")) / f"job-{job}"
    if (dest / "failure.json").is_file():
        return True
    private_dir(pending)
    ctx = pending / "context.json"
    data = json.loads(ctx.read_bytes()) if ctx.is_file() else {"schema": 1, "job_id": job, "pr": pr, "head": head}
    evidence = Evidence(root, job, pr, head)
    evidence.data = data
    evidence.original_saved = (pending / "proof.lean").is_file() or (pending / "manifest.json").is_file()
    bundle = bundle_path(submissions, pr, head)
    if bundle and not evidence.original_saved:
        evidence.from_bundle(bundle)
    if (pending / "proof.lean").is_file():
        saved = source_bytes(pending / "proof.lean")
        data["source_sha256"] = hashlib.sha256(saved).hexdigest()
        data["source_bytes"] = len(saved)
    data.update(run_id=run, run_attempt=1 if run else None, jenkins_build=build, jenkins_result=result,
                verdict=outcome or ("NO_VERDICT" if result == "SUCCESS" else result),
                archived_at=stamp(time.time()), observed_at=stamp(observed))
    data["source_status"] = "saved" if evidence.original_saved else "unavailable"
    if not evidence.original_saved:
        data.setdefault("source_note", "No original source was present in the runner or the retained intake bundle.")
    elif expected := data.get("task", {}).get("source_sha256"):
        data["matches_ticket_source"] = expected == data["source_sha256"]
    if "reason" not in data:
        data["reason"] = private_text(refusal[0]) if refusal else f"Formal result: {outcome or result}"
    save(pending / "failure.json", data)
    os.rename(pending, dest)
    sync_dir(dest.parent)
    sync_dir(pending.parent)
    (dest / "context.json").unlink(missing_ok=True)
    return True


def reconcile(db, submissions):
    location = os.environ.get("GOLDBACH_FAILURE_ARCHIVE")
    if not location:
        return
    root = private_dir(Path(location))
    setup(db)
    tables = {r[0] for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    for job, observed in db.execute("SELECT job_id,observed_at FROM failure_archive_queue WHERE done=0 ORDER BY job_id").fetchall():
        if archived_action(finalize, db, root, submissions, job, observed, tables):
            with db:
                db.execute("UPDATE failure_archive_queue SET done=1 WHERE job_id=?", (job,))
