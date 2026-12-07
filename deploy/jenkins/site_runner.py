"""Run a fixed-repository website, catalogue, GRH or proof check per Unix socket request."""

import json
import logging
import os
import re
import socketserver
import sqlite3
import subprocess
import tempfile
from collections import OrderedDict, deque
from contextlib import closing, contextmanager
from pathlib import Path
from threading import BoundedSemaphore, Event, Lock, Thread

import failure_archive
from assemble import poll as poll_assemblies

from desk_outbox import clear_active_job, initialize, mark_active_job
from event_jobs import desk_run_id
from formal_proof import judge
from github_app import GitHubApp
from prepare_proof import ProofRefused, grh_enabled, prepare
from verify_proof import KProofWorker, ProofCancelled

ROOT = Path("/opt/goldbach-ci")
TRUSTED_BASE = Path(os.environ.get("GOLDBACH_TRUSTED_BASE", ROOT / "lean-replay"))
SOCKET = Path("/run/goldbach-ci-site/runner.sock")
# The dispatcher may open extra pull-request-only slots; these limits stay overridable so a
# drop-in can widen the runner without a code change. Unset values keep the reviewed defaults.
MAX_PARALLEL_CHECKS = int(os.environ.get("GOLDBACH_MAX_PARALLEL_CHECKS", "13"))
MAX_SLOW_FORMAL_CHECKS = int(os.environ.get("GOLDBACH_MAX_SLOW_FORMAL_CHECKS", "9"))
MAX_THROTTLED_FORMAL_CHECKS = 2
MAX_GRH_FORMAL_CHECKS = int(os.environ.get("GOLDBACH_MAX_GRH_FORMAL_CHECKS", "3"))
HEARTBEAT_SECONDS = 15.0
PROOF_GITHUB = GitHubApp("/etc/goldbach-ci/github-app.pem", request_interval=0.25)
SLOW_FORMAL_SLOTS = BoundedSemaphore(MAX_SLOW_FORMAL_CHECKS)
THROTTLED_FORMAL_SLOTS = BoundedSemaphore(MAX_THROTTLED_FORMAL_CHECKS)
GRH_FORMAL_SLOTS = BoundedSemaphore(MAX_GRH_FORMAL_CHECKS)
KPROOF_WORKER = KProofWorker(Path(os.environ.get("GOLDBACH_KPROOF_STAGE_DIR", "/run/goldbach-ci-site/kproof-stage")))


class ActiveProofRegistry:
    """Track in-flight proof containers per PR and stop superseded revisions."""

    MAX_RECENT_BUNDLE_KEYS = 4096

    def __init__(self):
        self._lock = Lock()
        self._runs = {}
        self._latest_bundle_jobs = OrderedDict()

    def _prune_bundle_watermarks_locked(self):
        """Evict oldest watermarks past MAX_RECENT_BUNDLE_KEYS, pinning any newer than an active job."""
        if len(self._latest_bundle_jobs) <= self.MAX_RECENT_BUNDLE_KEYS:
            return
        active_ids = [
            e["job_id"] for e in self._runs.values()
            if e["pr"] == 0 and e["job_id"] is not None
        ]
        min_active = min(active_ids) if active_ids else None
        evictable = []
        for k, (wm_job_id, _wm_head) in self._latest_bundle_jobs.items():
            if len(self._latest_bundle_jobs) - len(evictable) <= self.MAX_RECENT_BUNDLE_KEYS:
                break
            if min_active is None or wm_job_id <= min_active:
                evictable.append(k)
        for k in evictable:
            self._latest_bundle_jobs.pop(k, None)

    def _claim_removals_locked(self, entry, targets):
        for name in entry["containers"]:
            if name in entry["removed_containers"]:
                continue
            if name in entry["removing_containers"]:
                entry["retry_remove_containers"].add(name)
                continue
            entry["removing_containers"].add(name)
            targets.append((entry, name))

    def _remove_containers(self, targets, *, log_prefix=None):
        pending = deque(targets)
        try:
            while pending:
                entry, name = pending.popleft()
                if log_prefix is not None:
                    logging.info("%s %s", log_prefix, name)
                succeeded = False
                exc_propagating = True
                try:
                    try:
                        res = subprocess.run(
                            ["docker", "rm", "-f", "-v", name],
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=15,
                        )
                    except (OSError, subprocess.SubprocessError):
                        logging.warning("Could not remove superseded container %s", name, exc_info=True)
                    else:
                        rc = getattr(res, "returncode", None)
                        if type(rc) is int and rc == 0:
                            succeeded = True
                        else:
                            logging.warning("docker rm returned %s for superseded container %s", rc, name)
                    exc_propagating = False
                finally:
                    with self._lock:
                        if not exc_propagating and succeeded:
                            entry["removing_containers"].discard(name)
                            entry["retry_remove_containers"].discard(name)
                            if name in entry["containers"]:
                                entry["removed_containers"].add(name)
                        elif (
                            not exc_propagating
                            and name in entry["retry_remove_containers"]
                            and name in entry["containers"]
                        ):
                            entry["retry_remove_containers"].discard(name)
                            pending.append((entry, name))
                        else:
                            entry["removing_containers"].discard(name)
                            entry["retry_remove_containers"].discard(name)
        finally:
            if pending:
                with self._lock:
                    for entry, name in pending:
                        entry["removing_containers"].discard(name)
                        entry["retry_remove_containers"].discard(name)

    def supersede(self, pr, current_head):
        if pr <= 0:
            return
        targets = []
        with self._lock:
            for entry in self._runs.values():
                if entry["pr"] == pr and entry["head"] != current_head:
                    entry["cancelled"].set()
                    self._claim_removals_locked(entry, targets)
        self._remove_containers(targets)

    def register_bundle(
        self, handle, gap, current_head, *,
        kind="", module="", statement_sha256="", shared=False, job_id=None,
    ):
        if shared or not handle or not gap or not current_head:
            return
        targets = []
        key = (handle.casefold(), gap, kind, module, statement_sha256)
        with self._lock:
            current_entries = [
                entry for entry in self._runs.values()
                if entry["pr"] == 0
                and entry["head"] == current_head
                and (job_id is None or entry["job_id"] in (None, job_id))
            ]
            # Pass 1: resolve the latest winning (job_id, head) before cancelling anyone.
            matching_others = [
                entry for entry in self._runs.values()
                if entry not in current_entries
                and entry.get("bundle_key") == key
                and entry["head"] != current_head
            ]
            best = self._latest_bundle_jobs.get(key)
            for entry in matching_others:
                other_job_id = entry["job_id"]
                if other_job_id is not None and not entry["cancelled"].is_set():
                    if best is None or other_job_id > best[0]:
                        best = (other_job_id, entry["head"])

            superseded_by_newer = False
            effective_job_id = job_id
            if job_id is not None and best is not None and best[0] > job_id:
                if best[1] != current_head:
                    superseded_by_newer = True
                else:
                    # Same-head retry of the winning head inherits the winning head's rank.
                    effective_job_id = best[0]

            # Pass 2: a superseded caller only cancels itself; only the winning head cancels older runs.
            if superseded_by_newer:
                for cur in current_entries:
                    cur["cancelled"].set()
                    self._claim_removals_locked(cur, targets)
            else:
                for entry in matching_others:
                    other_job_id = entry["job_id"]
                    if effective_job_id is None or other_job_id is None or other_job_id < effective_job_id:
                        entry["cancelled"].set()
                        self._claim_removals_locked(entry, targets)
                for cur in current_entries:
                    cur["bundle_key"] = key
                if job_id is not None:
                    prev = self._latest_bundle_jobs.get(key)
                    if prev is None or job_id >= prev[0]:
                        self._latest_bundle_jobs[key] = (job_id, current_head)
                        self._latest_bundle_jobs.move_to_end(key)
                        self._prune_bundle_watermarks_locked()
        self._remove_containers(
            targets,
            log_prefix=f"Cancelling superseded bundle container for {handle} on {gap}:",
        )

    @contextmanager
    def track(self, pr, head, *, job_id=None):
        token = object()
        cancelled = Event()
        entry = {
            "pr": pr,
            "head": head,
            "job_id": job_id,
            "cancelled": cancelled,
            "containers": set(),
            "removing_containers": set(),
            "retry_remove_containers": set(),
            "removed_containers": set(),
            "bundle_key": None,
        }
        with self._lock:
            self._runs[token] = entry

        def on_container(name, started):
            targets = []
            with self._lock:
                if started:
                    entry["containers"].add(name)
                    if cancelled.is_set():
                        self._claim_removals_locked(entry, targets)
                else:
                    entry["containers"].discard(name)
                    entry["removing_containers"].discard(name)
                    entry["retry_remove_containers"].discard(name)
                    entry["removed_containers"].discard(name)
            if targets:
                self._remove_containers(targets)

        try:
            yield on_container, cancelled
        finally:
            with self._lock:
                self._runs.pop(token, None)
                self._prune_bundle_watermarks_locked()


ACTIVE_PROOFS = ActiveProofRegistry()


def run_with_keepalive(wfile, keepalive, action, *, on_tick=None, interval=HEARTBEAT_SECONDS):
    if not keepalive and on_tick is None:
        result = action()
        try:
            wfile.write(f"{result}\n".encode())
        except OSError:
            pass
        return result

    done = Event()
    outcome = [3]

    def worker():
        try:
            outcome[0] = action()
        except BaseException:
            logging.exception("Unhandled site runner worker exception")
            outcome[0] = 3
        finally:
            done.set()

    thread = Thread(target=worker, daemon=True)
    thread.start()
    while not done.wait(interval):
        if on_tick is not None:
            try:
                on_tick()
            except Exception:
                logging.warning("Could not refresh active job heartbeat", exc_info=True)
        if keepalive:
            try:
                wfile.write(b"running\n")
                wfile.flush()
            except OSError:
                keepalive = False
    thread.join()
    try:
        wfile.write(f"{outcome[0]}\n".encode())
        wfile.flush()
    except OSError:
        pass
    return outcome[0]


class RunnerServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    request_queue_size = 16
    daemon_threads = True

    def __init__(self, address, handler):
        self.slots = BoundedSemaphore(MAX_PARALLEL_CHECKS)
        super().__init__(address, handler)

    def process_request(self, request, client_address):
        self.slots.acquire()
        try:
            super().process_request(request, client_address)
        except BaseException:
            self.slots.release()
            raise

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self.slots.release()


class Handler(socketserver.StreamRequestHandler):
    def handle(self):
        self.connection.settimeout(15)
        line = self.rfile.readline(128)
        formal = re.fullmatch(rb"formal ([1-9][0-9]{0,17})( keepalive)?\n", line)
        if formal:
            job_id = int(formal[1])
            database = os.environ.get("GOLDBACH_CI_DATABASE")

            def refresh_heartbeat():
                if database:
                    with closing(sqlite3.connect(database, timeout=15)) as db:
                        mark_active_job(db, job_id)

            run_with_keepalive(self.wfile, bool(formal[2]), lambda: check_formal(job_id),
                               on_tick=refresh_heartbeat if database else None)
            return
        proof = re.fullmatch(rb"proof ([1-9][0-9]{0,9}) ([a-f0-9]{40})( keepalive)?\n", line)
        if proof:
            pr_number, head = int(proof[1]), proof[2].decode()
            run_with_keepalive(self.wfile, bool(proof[3]), lambda: check_proof(pr_number, head))
            return
        request = re.fullmatch(rb"(catalogue |grh )?([a-f0-9]{40})\n", line)
        if request is None:
            self.wfile.write(b"2\n")
            return
        if request[1] == b"grh " and not grh_enabled():
            self.wfile.write(b"3\nGRH verification is temporarily disabled\n")
            return
        sha = request[2].decode()
        diagnostics = b""
        try:
            with tempfile.TemporaryDirectory(prefix="goldbach-site-") as temporary:
                stage = Path(temporary)
                stage.chmod(0o755)
                # The archive download of the whole repository takes minutes on a cold cache.
                subprocess.run([
                    "bash", str(ROOT / "controller/prepare-site-revision.sh"), sha, str(stage),
                    str(ROOT / "site-replay/check-site.sh"),
                ], check=True, timeout=600)
                if request[1] == b"grh ":
                    command = [ROOT / "controller/run-grh-revision.sh", stage / "source.tar"]
                elif request[1]:
                    command = [ROOT / "controller/run-catalogue-revision.sh", stage / "source.tar"]
                else:
                    command = [ROOT / "replay-site.sh", stage]
                if request[1] == b"grh ":
                    completed = subprocess.run([
                        "bash", "-o", "pipefail", "-c", 'bash "$@" 2>&1 | tail -c 32768',
                        "goldbach-grh", *command,
                    ], stdout=subprocess.PIPE, timeout=1850)
                    result = completed.returncode
                    diagnostics = completed.stdout
                else:
                    result = subprocess.run(["bash", *command], timeout=1850).returncode
        except (OSError, subprocess.SubprocessError):
            result = 3
        self.wfile.write(f"{result}\n".encode() + diagnostics)


def check_proof(number, head):
    try:
        base = TRUSTED_BASE.resolve(strict=True)
        with tempfile.TemporaryDirectory(prefix="goldbach-proof-") as temporary:
            work = Path(temporary)
            prepare(PROOF_GITHUB, number, head, base, work)
        ACTIVE_PROOFS.supersede(number, head)
    except ProofRefused as error:
        logging.info("Advisory file guard refused PR %s at %s: %s", number, head, error)
        return 1
    except (ValueError, OSError, subprocess.SubprocessError):
        logging.exception("Proof check failed for PR %s at %s", number, head)
        return 3
    return 0


def report_unjudged_run(database, job_id):
    """Queue the desk notice for a run the runner could not judge.

    A run that ends without a Lean verdict writes no outbox record of its own, so without this
    notice the task desk keeps the registered submission in verification forever. The queued
    ERROR record is delivered as a check failure, which finishes the lease so the author can
    register the submission again.
    """
    try:
        with closing(sqlite3.connect(database, timeout=15)) as db:
            initialize(db)
            row = db.execute(
                "SELECT pr, sha FROM ci_jobs WHERE id=? AND kind='authoritative'", (job_id,),
            ).fetchone()
            if row is None:
                return
            pr, head = row
            run = desk_run_id(db, job_id)
            payload = json.dumps({"pr": pr, "head_sha": head, "run_id": run, "run_attempt": 1,
                                  "verdict": "ERROR"}, sort_keys=True, separators=(",", ":")).encode()
            with db:
                db.execute(
                    "INSERT OR IGNORE INTO desk_outbox (run, attempt, payload) VALUES (?, 1, ?)",
                    (run, payload),
                )
    except Exception:
        logging.warning("Could not queue the unjudged run of job %s", job_id, exc_info=True)


def check_formal(job_id):
    database = os.environ.get("GOLDBACH_CI_DATABASE")
    desk_url = os.environ.get("GOLDBACH_DESK_URL")
    secret_file = os.environ.get("GOLDBACH_DESK_SECRET_FILE")
    if not all((database, desk_url, secret_file)):
        logging.error("Formal proof runner configuration is missing")
        return 3
    try:
        base = TRUSTED_BASE.resolve(strict=True)
        with closing(sqlite3.connect(database, timeout=15)) as db, tempfile.TemporaryDirectory(
                prefix="goldbach-formal-") as temporary:
            mark_active_job(db, job_id)
            try:
                job_row = db.execute(
                    "SELECT pr, sha FROM ci_jobs WHERE id=? AND kind='authoritative'", (job_id,),
                ).fetchone()
                pr_number, head = job_row if job_row is not None else (0, "")
                submissions_dir = os.environ.get(
                    "GOLDBACH_SUBMISSIONS_DIR",
                    str(Path(database).resolve().with_name("submissions")),
                )
                with failure_archive.capture(db, job_id, pr_number, head, Path(temporary), base,
                                             ROOT / "toolchains/lean-4.36.0", submissions_dir), \
                        ACTIVE_PROOFS.track(pr_number, head, job_id=job_id) as (on_container, cancelled):
                    run = judge(
                        db, PROOF_GITHUB, job_id, Path(temporary), base,
                        ROOT / "toolchains/lean-4.36.0", ROOT / "controller/build-ownership.sh",
                        desk_url=desk_url, secret=Path(secret_file).read_bytes().strip(),
                        on_revision=ACTIVE_PROOFS.supersede,
                        on_container=on_container, cancelled=cancelled,
                        on_bundle=ACTIVE_PROOFS.register_bundle,
                        submissions_dir=submissions_dir,
                        kproof_worker=KPROOF_WORKER,
                        slow_slots=SLOW_FORMAL_SLOTS,
                        throttled_slots=THROTTLED_FORMAL_SLOTS,
                        grh_slots=GRH_FORMAL_SLOTS,
                    )
                row = db.execute("SELECT payload FROM desk_outbox WHERE run=? AND attempt=1", (run,)).fetchone()
                if row is None:
                    report_unjudged_run(database, job_id)
                    return 3
                return {"ACCEPTED": 0, "REJECTED": 1, "ERROR": 3}[json.loads(row[0])["verdict"]]
            finally:
                clear_active_job(db, job_id)
    except ProofRefused as error:
        logging.warning("Formal submission refused for job %s: %s", job_id, error)
        return 1
    except ProofCancelled as error:
        logging.info("Cancelled superseded formal proof check for job %s: %s", job_id, error)
        report_unjudged_run(database, job_id)
        return 3
    except Exception:
        logging.exception("Formal proof infrastructure error for job %s", job_id)
        report_unjudged_run(database, job_id)
        return 3


def main():
    logging.basicConfig(level=logging.INFO, format="%(levelname)s:%(name)s:%(message)s")
    if os.environ.get("GOLDBACH_SOURCE_JUDGE") in {"leck", "compare"}:
        from leck_authority import check_release
        bundle = Path(os.environ["GOLDBACH_LECK_BUNDLE"]).resolve(strict=True)
        identity = check_release(TRUSTED_BASE.resolve(strict=True) / "lean", bundle)
        logging.info("Validated source judge admission %s before opening the runner socket", identity)
    with RunnerServer(str(SOCKET), Handler) as server:
        os.chown(SOCKET, 0, 1000)
        SOCKET.chmod(0o660)
        desk_url = os.environ.get("GOLDBACH_DESK_URL")
        secret_file = os.environ.get("GOLDBACH_DESK_SECRET_FILE")
        if desk_url and secret_file:
            Thread(target=poll_assemblies, daemon=True,
                   args=(server.slots, TRUSTED_BASE, ROOT, desk_url.rstrip("/"), secret_file)).start()
        server.serve_forever()


if __name__ == "__main__":
    main()
