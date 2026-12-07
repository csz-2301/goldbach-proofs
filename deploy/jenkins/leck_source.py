"""Judge sealed Goldbach artifacts with the native Leck SDK driver."""

import hashlib
import json
import os
import re
import secrets
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

from artifact_digests import file_digest, module_digests
from leck_authority import HEX, LIB, authority_id, digest, load_authority
from verdict_manifest import MODULE, PROOF_MODULE, build_manifest, cut_goal_text, module_path, trusted_source


POLICY = "goldbach.source/v1"
INSPECTOR = "goldbach.premises/v1"
JUDGE_UID = 65534
REJECT = re.compile(r"^REJECTED \(([a-z-]+)\): ")


class JudgeError(subprocess.SubprocessError):
    """No authoritative verdict was obtained."""

    private_diagnostic = None


class JudgeCancelled(JudgeError):
    pass


class JudgeRejected(ValueError):
    pass


def sha(data):
    return hashlib.sha256(data).hexdigest()


def log_event(event, **fields):
    print("Goldbach source judge " + json.dumps({"event": event, **fields}, sort_keys=True), flush=True)


@dataclass(frozen=True)
class Config:
    bundle: Path
    store: Path
    jobs: int = 4
    imports: Path | None = None
    goal_limits: dict | None = None

    @classmethod
    def read(cls, *, cpu_limit=4):
        bundle = Path(os.environ["GOLDBACH_LECK_BUNDLE"]).resolve(strict=True)
        store = Path(os.environ["GOLDBACH_LECK_STORE"]).resolve(strict=True)
        if not store.is_dir() or store == bundle or store in bundle.parents or bundle in store.parents:
            raise JudgeError("Expected separate native bundle and kernel store directories")
        jobs = int(os.environ.get("GOLDBACH_LECK_JOBS", "4"))
        if not 1 <= jobs <= 4 or cpu_limit < 1:
            raise JudgeError("Invalid Leck job limit")
        imports = None
        if raw := os.environ.get("GOLDBACH_LECK_IMPORTS"):
            path = Path(raw)
            imports = path.resolve(strict=True)
            if (not HEX.fullmatch(path.name) or imports.name != path.name or not imports.is_dir()
                    or imports == store or imports in store.parents or store in imports.parents):
                raise JudgeError("Expected a separately admitted immutable import snapshot")
        goal_limits = {}
        for field, env in (("maxHeartbeats", "GOLDBACH_LECK_GOAL_MAX_HEARTBEATS"),
                           ("maxRecDepth", "GOLDBACH_LECK_GOAL_MAX_REC_DEPTH")):
            if (value := os.environ.get(env)) is not None:
                if not re.fullmatch(r"[0-9]{1,10}", value) or int(value) > 0xFFFFFFFF:
                    raise JudgeError(f"Invalid {env}")
                goal_limits[field] = int(value)
        return cls(bundle, store, min(jobs, cpu_limit), imports, goal_limits or None)


def use_import_snapshot(config, directory):
    scope = directory / "imports.json"
    return config.imports is not None and scope.is_file() and "Main" in json.loads(scope.read_bytes())["targets"]


def binding(name, host, inside, primary=None):
    hashes = [primary or file_digest(host).hex()]
    for ext in (".server", ".private"):
        part = Path(str(host) + ext)
        if part.exists():
            hashes.append(file_digest(part).hex())
    if len(hashes) not in (1, 3):
        raise JudgeError("Incomplete compiled module")
    return {"name": name, "path": str(inside), "sha256": hashes}


def prepare(work, project, request_dir, authority, kind, module, compiled, cache, *, goal_limits=None):
    if not PROOF_MODULE.fullmatch(module) or kind not in {"check", "refute", "reduce"}:
        raise JudgeError("Invalid task selector")
    outside = (work / "outside-build-order.txt").read_text().splitlines()
    pinned = (work / "base-imports.txt").read_text().splitlines()
    order = work / "submission-build-order.txt"
    submitted = order.read_text().splitlines() if order.is_file() else [module]
    if (any(not PROOF_MODULE.fullmatch(n) for n in outside)
            or any(not MODULE.fullmatch(n) for n in pinned) or set(submitted).intersection(outside)
            or submitted[-1:] != [module] or any(not PROOF_MODULE.fullmatch(n) for n in submitted)):
        raise JudgeError("Invalid guarded closure")
    base_names = [n for n in pinned if n != "ResearchSupport.Defs" and not n.startswith("ResearchSupport.Defs.")]
    pinned_hashes = module_digests(project, base_names, cache)
    modules = []
    for n in [*outside, *submitted, *base_names]:
        rel = Path(module_path(n)).with_suffix(".olean")
        host = project / LIB / rel if n in pinned_hashes else compiled / rel
        primary = pinned_hashes[n].hex() if n in pinned_hashes else None
        modules.append(binding(n, host, Path("/project") / LIB / rel, primary))
    roots = ["/project/" + p for p in authority["roots"]]
    manifest = {"targets": [module], "modules": modules, "baseline": {
        "modules": ["Mathlib", "ResearchSupport.Defs"], "identity": authority["foundation"], "search_path": roots}}
    stmt = (work / "statement.txt").read_bytes().decode("utf-8")
    expected = f"¬ ({stmt})" if kind == "refute" else stmt
    (request_dir / "expected").write_bytes(stmt.encode())
    request_id = secrets.token_hex(16)
    req = {"id": request_id, "theorem": module, "kind": kind}
    if goal_limits:
        req["goal_limits"] = goal_limits
    (request_dir / "modules.json").write_text(json.dumps(manifest), encoding="utf-8")
    if len(submitted) > 1:
        aux = {**manifest, "targets": submitted[:-1]}
        (request_dir / "aux.json").write_text(json.dumps(aux), encoding="utf-8")
    # Only pin actual public imports identified by the source guard. The SDK
    # independently verifies this set and compares each reachable byte digest
    # against subsequent requests before using the in-memory prefix.
    used_path, scopes_path = work / "submission-outside-imports.json", work / "outside-pinned-imports.json"
    if used_path.is_file() and scopes_path.is_file():
        used = json.loads(used_path.read_bytes())
        scope = json.loads(scopes_path.read_bytes()).get(module, [])
        if not isinstance(used, list) or not set(used).issubset(outside) or not set(scope).issubset(pinned):
            raise JudgeError("Invalid actual import scope")
        pin = (["Main"] if "Main" in scope else []) + [n for n in outside if n in used]
        if pin:
            imports = {**manifest, "targets": pin, "modules": [b for b in modules if b["name"] not in submitted]}
            (request_dir / "imports.json").write_text(json.dumps(imports), encoding="utf-8")
    (request_dir / "request.jsonl").write_text(json.dumps(req) + "\n", encoding="utf-8")
    return stmt, expected, modules, roots, request_id


def decode(result, module, kind, stmt, expected, proof, project, request_id, foundation, *, work=None,
           auxiliary_keys=None, goal_limits=None):
    if result.returncode not in (0, 1):
        detail = None
        try:
            row = json.loads((result.stdout or "").splitlines()[-1])
            report = row["report"]
            code = report.get("code", "incomplete")
            if (result.returncode == 2 and row.get("id") == request_id and report.get("outcome") == "incomplete"
                    and code in ("reference_goal_error", "effective_goal_error", "request_error")
                    and isinstance(report.get("reason"), str)):
                detail = "".join(c if c.isprintable() else " " for c in report["reason"][:1000]).strip()
        except (AttributeError, KeyError, TypeError, ValueError, IndexError):
            code = "worker_exit"
        if not isinstance(code, str) or not re.fullmatch("[a-z_]{1,48}", code):
            code = "worker_exit"
        error = JudgeError(f"Leck did not complete ({code}, exit {result.returncode})")
        if detail:
            error.private_diagnostic = f"{code}: {detail}"
        raise error
    try:
        setup, row = map(json.loads, result.stdout.splitlines())
        pinned = row.get("pinned_imports", 0)
        if (type(pinned) is not int or type(setup["issued_imports"]) is not int
                or not 0 <= pinned <= setup["issued_imports"] or type(row["line"]) is not int
                or row["line"] < 1 or row["id"] != request_id):
            raise JudgeError("Unexpected SDK envelope")
        r = row["report"]
        reference = row["reference_goal"]
        reference_source = {"format": 1, "foundation": foundation, "text": stmt}
        if goal_limits:
            reference_source["limits"] = goal_limits
        if not HEX.fullmatch(reference) or row["reference_source"] != reference_source:
            raise JudgeError("Judge did not issue the registered proposition")
        if kind == "refute" and r.get("code") in {"matched", "goal_mismatch", "host_policy"}:
            application = {"operator": "Not", "argument": reference, "argument_source": row["reference_source"]}
            applied_key = digest(["leck.goal.application.v1", "Not", reference])
            if (r.get("goal_application") != application or "goal_source" in r
                    or r.get("goal") != applied_key or row.get("effective_goal") != applied_key):
                raise JudgeError("Refutation witness is not bound to the negation of the registered proposition")
        if result.returncode == 1 and r["outcome"] == "rejected":
            code = r.get("code")
            if r.get("stage") == "inspection":
                ins = r["inspection"]
                if (ins["inspector"] != INSPECTOR or ins["module"] != module or ins["theorem"] != module
                        or ins["state"] != "rejected" or ins["reference"] != reference):
                    raise JudgeError("Unbound inspection rejection")
            elif code and (r["schema_version"] != 2 or r["module"] != module or r["theorem"] != module
                           or r["targets"] != [module] or r["module_outcome"] != "verified"
                           or r["goal_policy"]["id"] != POLICY):
                raise JudgeError("Unbound theorem rejection")
            if code == "goal_mismatch":
                # CheckLemma reports disallowed axioms before a statement mismatch.
                if "sorryAx" in r.get("axioms", []):
                    raise JudgeRejected("REJECTED (sorry): the registered theorem uses sorry")
                if set(r.get("axioms", [])) - {"propext", "Classical.choice", "Quot.sound"}:
                    raise JudgeRejected("REJECTED (axiom): the registered theorem uses an unapproved axiom")
                raise JudgeRejected("REJECTED (statement): theorem differs from the frozen proposition")
            if code in {"wrong_owner", "not_a_theorem", "unknown_theorem"}:
                raise JudgeRejected("REJECTED (no-theorem): registered theorem missing from the target")
            if code in {"host_policy", "host_inspection"} and REJECT.match(r.get("reason", "")):
                raise JudgeRejected(r["reason"].splitlines()[0])
            # The SDK's module report distinguishes a kernel rejection from a broken worker.
            if not code and r.get("targets") == [module] and any(m["state"] == "rejected" for m in r["modules"]):
                raise JudgeRejected("REJECTED (kernel): kernel refused a compiled module")
            raise JudgeError("Unrecognized negative result from Leck")
        if (result.returncode or r["schema_version"] != 2 or r["outcome"] != "verified"
                or r["module_outcome"] != "verified" or r["code"] != "matched" or r["matches_goal"] is not True
                or r["module"] != module or r["theorem"] != module or r["targets"] != [module]
                or r["goal_policy"] != {"id": POLICY, "state": "passed"} or not HEX.fullmatch(r["goal"])):
            raise JudgeError("Incomplete theorem or policy witness")
        target, = [m for m in r["modules"] if m["name"] == module]
        if target["replay_count"] != 1 or target["state"] != "replayed":
            raise JudgeError("Submission was not freshly replayed")
        for m in r["modules"]:
            if m["state"] not in {"reused", "replayed"}:
                raise JudgeError("Unverified dependency")
        if auxiliary_keys is not None:
            keys = {m["name"]: m["key"] for m in r["modules"] if m["name"] in auxiliary_keys}
            if keys != auxiliary_keys:
                raise JudgeError("Entry and auxiliary replay used different artifact keys")
        manifest = build_manifest("\n".join(r["policy"]), module, proof,
                                  lambda name: trusted_source(project, name).read_bytes(), kind, work=work)
        # Preserve Lean import order in the receipt. SDK scheduling order can differ.
        names = [x["module"] for x in manifest["rests_on"]]
        if len(set(names)) != len(names) or sorted(names) != sorted(m["name"] for m in r["modules"]):
            raise JudgeError("Manifest and kernel closure disagree")
        if kind == "reduce":
            ins = r["inspection"]
            if (ins["state"] != "inspected" or ins["module"] != module or ins["theorem"] != module
                    or ins["inspector"] != INSPECTOR or ins["reference"] != reference
                    or ins["value"] != manifest["children"]):
                raise JudgeError("Cut inspection differs from the witnessed premises")
            expected = cut_goal_text(manifest["children"], stmt)
        if kind != "refute" and ("goal_application" in r
                or r["goal_source"] != {**reference_source, "text": expected}
                or r["goal"] != row["effective_goal"] or (kind == "check" and r["goal"] != reference)):
            raise JudgeError("Witness uses a different proposition or context")
        stats = {"reused": sum(m["state"] == "reused" for m in r["modules"]),
                 "modules": len(r["modules"]), "target_replays": target["replay_count"],
                 "pinned_imports": pinned, "goal_cache_hit": r.get("goal_cache_hit"),
                 "sdk_ms": r.get("timings_ms", {}), "request_ms": row.get("stages_ms", {})}
        if row["line"] == 1:
            stats["setup"] = {k: setup[k] for k in ("setup_ms", "pin_ms", "warm_ms", "warmed_prefix") if k in setup}
        return manifest, stats, sha(expected.encode()), reference, r["goal"]
    except (KeyError, TypeError, ValueError, AttributeError) as exc:
        if isinstance(exc, JudgeRejected):
            raise
        raise JudgeError("Malformed native judge receipt") from exc


def command(name, project, compiled, toolchain, config, input_dir, scratch, roots, image, seconds, memory,
            *, resident=False, pin=False, auxiliary=False):
    def mount(src, dest, writable=False):
        return ["--mount", f"type=bind,source={src},target={dest}" + ("" if writable else ",readonly")]
    archive = config.imports if pin and use_import_snapshot(config, input_dir) else None
    if auxiliary:
        invocation = ["/judge/leck", "verify", "--prepared", "/request/aux.json", "--fresh", "--json",
                      "--artifact-dir", "/store", "--jobs", str(config.jobs), "--threads-per-module", "1"]
    else:
        invocation = ["/judge/driver", "--toolchain-dir", "/project", "--jobs", str(config.jobs), "--threads-per-module", "1",
                      "--requests", "/dev/stdin" if resident else "/request/request.jsonl",
                      *(["--warm-imports", "/request/imports.json"] if pin else ["--authority", "/request/modules.json"]),
                      *(["--readonly-imports", "/imports", "--snapshot-id", archive.name] if archive else []), "/store"]
    return ["docker", "run", "--rm", *(["-i"] if resident else []), "--name", name, "--pull", "never", "--runtime", "runc",
               "--network", "none", "--read-only", "--user", f"{JUDGE_UID}:{JUDGE_UID}", "--cap-drop", "ALL",
               "--security-opt", "no-new-privileges", "--pids-limit", "128", "--cpus", str(config.jobs),
               "--memory", memory, "--memory-swap", memory, "--log-driver", "none", "--ulimit", "core=0:0",
               *mount(project, "/project"), *mount(compiled / "Conjectures", "/project/" + LIB + "/Conjectures"),
               *mount(toolchain, "/toolchain"), *mount(config.bundle, "/judge"), *mount(input_dir, "/request"),
               *mount(config.store, "/store", True), *mount(scratch, "/tmp", True),
               *(mount(archive, "/imports") if archive else []),
               "--env", "PATH=/toolchain/bin:/usr/bin:/bin", "--env", "HOME=/tmp", "--env", "LEAN_SYSROOT=/toolchain",
               "--env", "LEAN_NUM_THREADS=1", "--env", "LECK_WORKER=/judge/worker",
               "--env", "GOLDBACH_JUDGE_PATH=" + ":".join(roots), "--workdir", "/tmp",
               "--entrypoint", "/usr/bin/timeout", image, "--kill-after=10", str(seconds), *invocation]


def isolated(cmd, name, seconds, on_container):
    if on_container:
        on_container(name, True)
    try:
        return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                              encoding="utf-8", errors="replace", timeout=seconds + 60)
    except subprocess.TimeoutExpired as exc:
        subprocess.run(["docker", "rm", "-f", name], capture_output=True, timeout=20)
        raise JudgeError("Native container exceeded the host deadline") from exc
    finally:
        if on_container:
            on_container(name, False)


def judge(work, project, toolchain, kind, module, config, seconds, memory, *, marker=None, on_container=None,
          cancelled=None, cache=None, emit=log_event):
    start = time.monotonic()
    deadline = start + seconds

    def remaining():
        budget = int(deadline - time.monotonic())
        if budget < 1:
            raise JudgeError("Native judge exceeded the shared replay deadline")
        return budget

    authority, release = load_authority(project, config.bundle, marker)
    compiled = work / "compiled"
    with tempfile.TemporaryDirectory(prefix="goldbach-leck-") as area:
        root = Path(area)
        input_dir, scratch = root / "request", root / "tmp"
        input_dir.mkdir(mode=0o755)
        scratch.mkdir()
        os.chown(scratch, JUDGE_UID, JUDGE_UID)
        stmt, expected, modules, roots, request_id = prepare(
            work, project, input_dir, authority, kind, module, compiled, cache, goal_limits=config.goal_limits)
        for path in input_dir.iterdir():
            path.chmod(0o444)
        if cancelled is not None and cancelled.is_set():
            raise JudgeCancelled()
        aux_path = input_dir / "aux.json"
        auxiliary_keys = None
        if auxiliary := aux_path.is_file():
            targets = set(json.loads(aux_path.read_bytes())["targets"])
            name = "goldbach-leck-" + secrets.token_hex(8)
            budget = remaining()
            cmd = command(name, project, compiled, toolchain, config, input_dir, scratch, roots,
                          release["engine"]["image"], budget, memory, auxiliary=True)
            replay = isolated(cmd, name, budget, on_container)
            if cancelled is not None and cancelled.is_set():
                raise JudgeCancelled()
            if replay.returncode not in (0, 1):
                raise JudgeError(f"Leck auxiliary replay did not complete (exit {replay.returncode})")
            report = json.loads(replay.stdout)
            rows = [m for m in report["modules"] if m["name"] in targets]
            if set(report["targets"]) != targets:
                raise JudgeError("Leck auxiliary replay reported different targets")
            if replay.returncode == 1 and report["outcome"] == "rejected":
                raise JudgeRejected("REJECTED (kernel): kernel refused a compiled module")
            if (replay.returncode or report["outcome"] != "verified" or len(rows) != len(targets)
                    or {m["name"] for m in rows} != targets
                    or any(m["state"] != "replayed" or m["replay_count"] != 1
                           or not HEX.fullmatch(m["key"]) for m in rows)):
                raise JudgeError("Submission auxiliaries were not freshly replayed")
            auxiliary_keys = {m["name"]: m["key"] for m in rows}
        result = None
        endpoint = os.environ.get("GOLDBACH_LECK_SOCKET")
        if endpoint:
            from leck_resident import request
            budget = remaining() if auxiliary else seconds
            result = request(endpoint, project, compiled, input_dir, authority_id(authority), budget, memory, cancelled,
                             jobs=config.jobs)
        lane = "resident" if result is not None else "isolated"
        if result is None:
            budget = remaining() if auxiliary else seconds
            name = "goldbach-leck-" + secrets.token_hex(8)
            cmd = command(name, project, compiled, toolchain, config, input_dir, scratch, roots,
                          release["engine"]["image"], budget, memory, pin=use_import_snapshot(config, input_dir))
            result = isolated(cmd, name, budget, on_container)
        if cancelled is not None and cancelled.is_set():
            raise JudgeCancelled()
        if auxiliary and time.monotonic() >= deadline:
            raise JudgeError("Native judge exceeded the shared replay deadline")
        foundation = digest(["leck.foundation.v1", release["engine"]["lean_commit"], "x86_64",
                             ["Mathlib", "ResearchSupport.Defs"], authority["foundation"]])
        manifest, stats, effective, reference, goal = decode(
            result, module, kind, stmt, expected, (work / "proof.lean").read_bytes(), project, request_id, foundation,
            work=work, auxiliary_keys=auxiliary_keys, goal_limits=config.goal_limits)
    target = next(m for m in modules if m["name"] == module)
    manifest["source_judge"] = {"engine": "leck", "version": release["engine"]["version"],
                                "authority": authority_id(authority), "module_parts": target["sha256"],
                                "statement": sha(stmt.encode()), "effective": effective,
                                "reference_goal": reference, "goal": goal}
    emit("accepted", engine="leck", lane=lane, module=module, kind=kind,
         seconds=round(time.monotonic() - start, 2), **stats)
    return manifest
