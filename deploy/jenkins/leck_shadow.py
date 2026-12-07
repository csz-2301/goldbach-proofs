"""One optional shadow job per node. It has no queue or verdict callbacks."""

import fcntl
import json
import os
import shutil
import subprocess
import sys
import syslog
import tempfile
from pathlib import Path

from leck_authority import digest
from leck_source import Config, JudgeError, JudgeRejected, REJECT, judge, log_event


def decision(manifest=None, rejected=None):
    if rejected is not None:
        match = REJECT.match(str(rejected))
        return ["rejected", match[1] if match else "unspecified"]
    return ["accepted", digest({k: v for k, v in manifest.items() if k != "source_judge"})]


def compare(expected, run):
    try:
        actual = decision(run())
    except JudgeRejected as exc:
        actual = decision(rejected=exc)
    return {"match": actual == expected, "reference": expected, "candidate": actual}


def submit(work, project, toolchain, kind, module, expected, seconds, memory, marker=None, *, cpu_limit=4):
    # Only link the sealed compilation on its original filesystem. Never wait
    # for the worker or copy a large artifact on the authoritative job's path.
    state = Path(os.environ["GOLDBACH_LECK_SHADOW_DIR"])
    if state.stat().st_mode & 0o077 or state.stat().st_uid != os.geteuid():
        raise ValueError("Expected a private controller-owned shadow directory")
    with (state / "slot.lock").open("ab") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            log_event("shadow_skipped", reason="busy", module=module)
            return
        spool = Path(tempfile.mkdtemp(prefix="sample-", dir=state))
        try:
            for file in ("proof.lean", "statement.txt", "base-imports.txt", "outside-build-order.txt"):
                shutil.copyfile(work / file, spool / file)
            for file in ("submission-outside-imports.json", "outside-pinned-imports.json", "submission-build-order.txt"):
                if (work / file).is_file():
                    shutil.copyfile(work / file, spool / file)
            manifest = work / "manifest.json"
            if manifest.is_file():
                shutil.copyfile(manifest, spool / manifest.name)
                for item in json.loads(manifest.read_bytes()):
                    source = Path("source") / item["path"].removeprefix("lean/")
                    (spool / source).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(work / source, spool / source)
            shutil.copytree(work / "compiled", spool / "compiled", copy_function=os.link)
            task = {"kind": kind, "module": module, "expected": expected,
                    "seconds": min(seconds, 1800), "memory": memory, "cpu_limit": cpu_limit,
                    "project": str(project.resolve(strict=True)), "toolchain": str(toolchain.resolve(strict=True)),
                    "marker": str(marker) if marker else None}
            (spool / "task.json").write_text(json.dumps(task))
            subprocess.Popen([sys.executable, "-B", __file__, str(spool)], pass_fds=(lock.fileno(),),
                             stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                             start_new_session=True)
        except BaseException:
            shutil.rmtree(spool)
            raise


def run(spool):
    task = json.loads((spool / "task.json").read_bytes())
    fields = {"event": "shadow_result", "module": task["module"], "kind": task["kind"]}
    def telemetry(event, **data):
        fields["metrics"] = data
    try:
        os.nice(10)
        fields.update(compare(task["expected"], lambda: judge(
            spool, Path(task["project"]), Path(task["toolchain"]), task["kind"], task["module"],
            Config.read(cpu_limit=task.get("cpu_limit", 1)),
            task["seconds"], task["memory"], marker=Path(task["marker"]) if task["marker"] else None, emit=telemetry)))
    except Exception as exc:
        fields.update(event="shadow_incomplete", error=type(exc).__name__)
        if isinstance(exc, JudgeError):
            fields["reason"] = str(exc)[:150]
    finally:
        syslog.openlog("goldbach-leck-shadow")
        syslog.syslog(syslog.LOG_INFO, json.dumps(fields, sort_keys=True))
        shutil.rmtree(spool)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
