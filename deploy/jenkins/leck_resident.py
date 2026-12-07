"""One reusable Leck SDK session behind a private, same-user Unix socket."""

import argparse
import json
import os
import secrets
import select
import shutil
import signal
import socket
import socketserver
import struct
import subprocess
import tempfile
import threading
import time
from dataclasses import replace
from pathlib import Path

from leck_authority import authority_id, load_authority
from leck_source import Config, JUDGE_UID, JudgeCancelled, JudgeError, command, log_event, use_import_snapshot


MAX_REPLY = 8 * 1024 * 1024


def write_line(stream, value):
    stream.sendall(json.dumps(value, separators=(",", ":")).encode() + b"\n")


def read_line(fd, deadline, limit, *, peer=None, cancelled=None):
    data = bytearray()
    while len(data) <= limit:
        left = deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("Source judge deadline reached")
        if cancelled is not None and cancelled.is_set():
            raise JudgeCancelled()
        ready, _, _ = select.select([fd] if peer is None else [fd, peer], [], [], min(left, 0.5))
        if peer is not None and peer in ready:
            raise JudgeCancelled("Caller disconnected")
        if fd in ready:
            chunk = os.read(fd, min(65536, limit + 1 - len(data)))
            if not chunk:
                raise JudgeError("Source judge connection closed")
            data.extend(chunk)
            if data.endswith(b"\n") and len(data) <= limit:
                return json.loads(data)
    raise JudgeError("Source judge response too large")


def request(endpoint, project, compiled, inputs, authority, seconds, memory, cancelled, *, jobs=1):
    with socket.socket(socket.AF_UNIX) as sock:
        try:
            sock.settimeout(2)
            sock.connect(endpoint)
        except (FileNotFoundError, ConnectionRefusedError, TimeoutError):
            # No job was sent. A one-shot worker uses the same native policy.
            return None
        write_line(sock, {"project": str(project.resolve()), "compiled": str(compiled.resolve()),
                          "inputs": str(inputs.resolve()), "authority": authority, "seconds": seconds, "memory": memory,
                          "jobs": jobs})
        reply = read_line(sock.fileno(), time.monotonic() + seconds + 60, MAX_REPLY, cancelled=cancelled)
    if reply.get("status") == "busy":
        return None
    if reply.get("status") != "done":
        raise JudgeError("Resident source judge did not complete: " + str(reply.get("error", "protocol")))
    row = reply["row"]
    status = {"verified": 0, "rejected": 1, "incomplete": 2}.get(row["report"]["outcome"], 2)
    return subprocess.CompletedProcess("resident judge", status, json.dumps(reply["setup"]) + "\n" + json.dumps(row))


class Slot:
    def __init__(self, args):
        self.args = args
        self.config = Config.read()
        self.lock = threading.Lock()
        self.proc = self.area = self.name = self.key = None
        self.until = 0
        self.count = 0
        self.draining = threading.Event()

    def stop(self):
        if self.proc:
            try:
                self.proc.stdin.close()
            except BrokenPipeError:
                pass
            try:
                self.proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                subprocess.run(["docker", "rm", "-f", self.name], capture_output=True, timeout=20)
                self.proc.wait(timeout=20)
            finally:
                self.proc.stdout.close()
                self.proc = None
        if self.area:
            self.area.cleanup()
            self.area = None
        self.name = self.key = None

    def idle(self):
        # socketserver runs housekeeping immediately after dispatching a request.
        # Poll a healthy worker without competing for the incoming request's slot.
        proc = self.proc
        if proc is None or (time.monotonic() < self.until and proc.poll() is None):
            return
        if self.lock.acquire(blocking=False):
            try:
                if self.proc and (time.monotonic() >= self.until or self.proc.poll() is not None):
                    self.stop()
            finally:
                self.lock.release()

    def evaluate(self, msg, peer):
        project = Path(msg["project"]).resolve(strict=True)
        if project.name != "lean" or project.parent.parent != self.args.snapshots:
            raise JudgeError("Project outside the trusted snapshot store")
        record, release = load_authority(project, self.config.bundle, self.args.admission)
        if authority_id(record) != msg["authority"] or msg["memory"] not in {"16g", "24g", "48g"}:
            raise JudgeError("Incompatible judge admission or resource class")
        seconds = msg["seconds"]
        if type(seconds) is not int or not 1 <= seconds <= 4500:
            raise JudgeError("Invalid judge deadline")
        deadline = time.monotonic() + seconds
        files = Path(msg["inputs"])
        pin = (files / "imports.json").is_file()
        requested_jobs = msg.get("jobs", 1)
        if type(requested_jobs) is not int or not 1 <= requested_jobs <= 4:
            raise JudgeError("Invalid requested job count")
        config = replace(self.config, jobs=min(requested_jobs, self.config.jobs))
        key = (project, msg["authority"], msg["memory"], pin, config.jobs, use_import_snapshot(config, files))
        if self.key != key or self.count >= self.args.max_requests or (self.proc and self.proc.poll() is not None):
            self.stop()
        if self.area is None:
            self.area = tempfile.TemporaryDirectory(prefix="worker-", dir=self.args.state)
        root = Path(self.area.name)
        input_dir, compiled, scratch = root / "request", root / "compiled", root / "tmp"
        community = compiled / "Conjectures"
        community.mkdir(parents=True, exist_ok=True)
        input_dir.mkdir(exist_ok=True)
        op = json.loads((files / "request.jsonl").read_bytes())
        for name in ("modules.json", "expected", *(["imports.json"] if pin and self.proc is None else [])):
            (input_dir / name).unlink(missing_ok=True)
            shutil.copyfile(files / name, input_dir / name)
            (input_dir / name).chmod(0o444)
        def link_or_copy(src, dst):
            try:
                os.link(src, dst)
            except OSError:
                shutil.copyfile(src, dst)
        shutil.copytree(Path(msg["compiled"]) / "Conjectures", community, dirs_exist_ok=True, copy_function=link_or_copy)
        try:
            if self.proc is None:
                self.name = "goldbach-leck-resident-" + secrets.token_hex(6)
                scratch.mkdir()
                os.chown(scratch, JUDGE_UID, JUDGE_UID)
                roots = ["/project/" + p for p in record["roots"]]
                cmd = command(self.name, project, compiled, self.args.toolchain, config, input_dir, scratch,
                              roots, release["engine"]["image"], 7200, msg["memory"], resident=True, pin=pin)
                self.proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                             stderr=subprocess.DEVNULL)
                self.setup = read_line(self.proc.stdout.fileno(), deadline, 65536, peer=peer, cancelled=self.draining)
                issued = self.setup.get("issued_imports")
                if type(issued) is not int or issued < 0 or bool(issued) != pin:
                    raise JudgeError("Unexpected resident authority")
                self.key, self.count = key, 0
            self.proc.stdin.write(json.dumps(op).encode() + b"\n")
            self.proc.stdin.flush()
            row = read_line(self.proc.stdout.fileno(), deadline, MAX_REPLY - 65536, peer=peer, cancelled=self.draining)
            self.count += 1
            if row.get("id") != op["id"] or row.get("line") != self.count:
                raise JudgeError("Resident response belongs to another request")
            self.until = time.monotonic() + self.args.idle_seconds
            result = {"status": "done", "setup": self.setup, "row": row}
            log_event("resident_request", sequence=self.count, outcome=row["report"].get("outcome"),
                      seconds=round(seconds - (deadline - time.monotonic()), 2))
            if row["report"].get("outcome") == "incomplete":
                self.stop()
            return result
        finally:
            # Never leave the previous target discoverable when the next request starts.
            if community.exists():
                for child in community.iterdir():
                    if child.is_dir():
                        shutil.rmtree(child)
                    else:
                        child.unlink()


class Handler(socketserver.BaseRequestHandler):
    def handle(self):
        sock = self.request
        sock.settimeout(20)
        _, uid, _ = struct.unpack("3i", sock.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12))
        if uid != os.geteuid():
            return
        msg = read_line(sock.fileno(), time.monotonic() + 5, 16384)
        slot = self.server.slot
        if not slot.lock.acquire(blocking=False):
            write_line(sock, {"status": "busy"})
            return
        try:
            write_line(sock, slot.evaluate(msg, sock.fileno()))
        except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
            slot.stop()
            log_event("resident_reset", error=type(exc).__name__)
            try:
                write_line(sock, {"status": "incomplete", "error": type(exc).__name__})
            except OSError:
                pass
        finally:
            slot.lock.release()


class Server(socketserver.ThreadingUnixStreamServer):
    def service_actions(self):
        self.slot.idle()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--state", type=Path, required=True, help="existing private controller-owned directory")
    p.add_argument("--snapshots", type=Path, required=True)
    p.add_argument("--toolchain", type=Path, required=True)
    p.add_argument("--admission", type=Path, help="external admission for a single immutable offline snapshot")
    p.add_argument("--max-requests", type=int, default=16)
    p.add_argument("--idle-seconds", type=int, default=90)
    args = p.parse_args()
    args.snapshots, args.toolchain = args.snapshots.resolve(strict=True), args.toolchain.resolve(strict=True)
    if (args.state.stat().st_uid != os.geteuid() or args.state.stat().st_mode & 0o077
            or min(args.max_requests, args.idle_seconds) < 1):
        p.error("expected a private state directory and positive limits")
    endpoint = args.state / "judge.sock"
    import fcntl
    def stop_service(*_):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, stop_service)
    with (args.state / "service.lock").open("ab") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        endpoint.unlink(missing_ok=True)
        with Server(str(endpoint), Handler) as server:
            endpoint.chmod(0o600)
            server.slot = Slot(args)
            try:
                server.serve_forever()
            except KeyboardInterrupt:
                pass
            finally:
                server.slot.draining.set()
                server.server_close()
                server.slot.stop()
                endpoint.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
