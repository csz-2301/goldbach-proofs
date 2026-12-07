"""Compile a prepared proof and verify its statement in a separate sandbox."""

import json
import logging
import os
import re
import secrets
import selectors
import shutil
import subprocess
import tempfile
import time
from contextlib import ExitStack, suppress
from pathlib import Path
from threading import Lock
from types import SimpleNamespace

import failure_archive
from artifact_digests import file_digest
from kernel_replay_cache import prepare_grh, prepare_imports, prepare_kproof, snapshot_generation
from lean_dep_cache import (
    OUTSIDE_IMPORT, PinnedInputs, cached_export, compile_cached, compile_context, export_key, key as cache_key,
    kproof_suffix, migrated_export_key, pinned_scopes, store_cached,
)
from verdict_manifest import GRH_MODULE, MODULE, PROOF_MODULE, build_manifest, module_path, trusted_source

PROOF_CPUS = 6
LEAN_TSTACK_KB = 65536
COMPILER_SIGNAL_EXITS = {
    134: "SIGABRT",
    135: "SIGBUS",
    136: "SIGFPE",
    139: "SIGSEGV",
}
DEPENDENCY_COMPILE_SECONDS = 30 * 60
# The judging machine allows one hour for the whole submission build.
SUBMISSION_COMPILE_SECONDS = 60 * 60
KERNEL_VERIFY_SECONDS = 20 * 60
KPROOF_CHECK_SECONDS = 30
KPROOF_EXPORT_SECONDS = 120
# A proof that rests on the GRH modules loads their whole development (803 modules) and has
# every constant they contribute sent to the kernel again on top of the whole pinned library.
# Measured on the isolated runner: the replay alone takes about 25 minutes and 9 GiB on one
# core, so such a proof gets more cores, more memory and longer limits for every step.
GRH_PROOF_CPUS = 16
GRH_MEMORY = "48g"
GRH_DEPENDENCY_COMPILE_SECONDS = 30 * 60
GRH_SUBMISSION_COMPILE_SECONDS = 60 * 60
GRH_KERNEL_VERIFY_SECONDS = 75 * 60
GRH_KPROOF_CHECK_SECONDS = 600
GRH_KPROOF_EXPORT_SECONDS = 600
KPROOF_MAX_REUSE = 100
KPROOF_LARGE_RECYCLE_BYTES = 16 * 1024 * 1024
KPROOF_MAX_AGE_SECONDS = 30 * 60
IMAGE = "docker.m.daocloud.io/jenkins/jenkins@sha256:4d85f6cf5a8939647921564952d12a5a761f32a3bc520c2f4e5c3cafa7ea660f"
TAMPER_KPROOF_REJECTIONS = (
    "REJECTED (sorry):",
    "REJECTED (axiom):",
    "REJECTED (kproof):",
    "REJECTED (reserved-name):",
    "REJECTED (not-a-project-module):",
)
MALFORMED_KPROOF_PREFIX = "REJECTED (kproof): malformed kproof artifact:"


def is_kproof_limit_fallback(reason):
    text = str(reason or "").strip()
    return text.startswith(MALFORMED_KPROOF_PREFIX) and (
        "exceeds byte limit in kproof" in text or "exceeds limit" in text
    )


def classify_kproof_rejection(reason):
    text = str(reason or "").strip()
    if text.startswith(MALFORMED_KPROOF_PREFIX):
        return "ordinary"
    if any(text.startswith(prefix) for prefix in TAMPER_KPROOF_REJECTIONS):
        return "tamper"
    return "ordinary"


class ProofRejected(ValueError):
    """The trusted verifier returned a proof rejection."""


class ProofCancelled(RuntimeError):
    """An in-flight proof check was cancelled because a newer revision superseded it."""


def verifier_manifest(result, module, proof, read_source, kind="check", *, seconds=KERNEL_VERIFY_SECONDS, memory="16g",
                      work=None):
    if result.returncode == 124:
        raise ProofRejected(f"REJECTED (timeout): kernel verification exceeded the {seconds // 60}-minute time limit")
    if result.returncode == 137:
        raise ProofRejected(f"REJECTED (memory): kernel verification exceeded the {memory} memory or time limit")
    lines = (result.stdout or "").splitlines()
    if result.returncode == 1 and lines and re.match(r"^REJECTED \([a-z-]+\): ", lines[-1]):
        raise ProofRejected(lines[-1])
    result.check_returncode()
    return build_manifest(result.stdout, module, proof, read_source, kind, work=work)


def check_cache(project, work):
    build = project / ".lake/build"
    if not (build / "bin/checklemma").is_file():
        raise FileNotFoundError("The trusted Lean cache has no checklemma executable")
    for module in (work / "base-imports.txt").read_text().splitlines():
        if not MODULE.fullmatch(module):
            raise ValueError("Invalid trusted dependency module")
        artifact = (build / "lib/lean").joinpath(*module.split(".")).with_suffix(".olean")
        if not artifact.is_file():
            raise FileNotFoundError(f"The trusted Lean cache is missing {module}")


def mode_for(work):
    kind_path = work / "task.kind"
    task_kind = kind_path.read_text().strip() if kind_path.exists() else "prove"
    return {"prove": "check", "cut": "reduce", "refute": "refute"}[task_kind]


def grh_reached(work):
    """Whether the guarded closure reaches the GRH modules, whose kernel replay is long."""
    try:
        names = (work / "base-imports.txt").read_text().splitlines()
    except OSError:
        # A prepared proof always has the closure; a unit test may exercise the sandbox alone.
        return False
    return any(GRH_MODULE.fullmatch(name) for name in names)


def limits(work):
    """The sandbox limits for this proof; a proof that rests on the GRH modules gets more."""
    if grh_reached(work):
        return SimpleNamespace(cpus=GRH_PROOF_CPUS, memory=GRH_MEMORY,
                               dependency_seconds=GRH_DEPENDENCY_COMPILE_SECONDS,
                               submission_seconds=GRH_SUBMISSION_COMPILE_SECONDS,
                               kernel_seconds=GRH_KERNEL_VERIFY_SECONDS,
                               kproof_seconds=GRH_KPROOF_CHECK_SECONDS,
                               export_seconds=GRH_KPROOF_EXPORT_SECONDS)
    return SimpleNamespace(cpus=PROOF_CPUS, memory="16g",
                           dependency_seconds=DEPENDENCY_COMPILE_SECONDS,
                           submission_seconds=SUBMISSION_COMPILE_SECONDS,
                           kernel_seconds=KERNEL_VERIFY_SECONDS,
                           kproof_seconds=KPROOF_CHECK_SECONDS,
                           export_seconds=KPROOF_EXPORT_SECONDS)


def module_threads(scope, job_threads):
    if scope is None:
        return job_threads
    return GRH_PROOF_CPUS if any(GRH_MODULE.fullmatch(n) for n in scope) else PROOF_CPUS


def compiled_key(pinned, scope, name, source, parents):
    return cache_key(compile_context(pinned, scope), name, source, parents)


def replay_signature(result):
    """Compare public decisions, including axiom/manifest/child records, across replay paths."""
    lines = (result.stdout or "").splitlines()
    records = [line.partition("; kernel re-checked ")[0] for line in lines
               if line.startswith(("MODULES ", "DEFS ", "CHILD", "ACCEPTED (", "REJECTED ("))]
    return result.returncode, records


def stage_source_replay(store, staging, work, project, toolchain, compiled, dependencies, pinned_inputs, lim, certify,
                        *, wait=False, compiled_digests=None):
    pinned = pinned_inputs.modules.keys()
    grh = {n for n in pinned if GRH_MODULE.fullmatch(n)}

    def stage_grh(inputs, names, seconds):
        return prepare_grh(store, inputs, project, toolchain, names, pinned_inputs,
                           lambda out: certify(inputs, out, seconds, "--certify-grh"), wait=wait)

    fallback = (None, 0)
    if grh:
        if not stage_grh(staging, grh, lim.kernel_seconds):
            return fallback
        fallback = ("--check-with-grh", len(grh))
    if not dependencies:
        return fallback

    guard_index = work / "outside-pinned-imports.json"
    if guard_index.is_file():
        scopes = json.loads(guard_index.read_bytes())
        if not isinstance(scopes, dict):
            raise ValueError("Invalid pinned import index")
    elif grh:
        # Snapshots made with the older guard still support GRH-only replay.
        return (None, 0) if wait else fallback
    else:
        scopes = dict.fromkeys(dependencies, sorted(pinned))

    for name in dependencies:
        names = scopes[name]
        if not isinstance(names, list) or any(not isinstance(n, str) or n not in pinned for n in names):
            raise ValueError(f"Invalid pinned imports for {name}")

    def certify_import(name, inputs, output, seconds):
        own_grh = grh.intersection(scopes[name])
        if own_grh:
            # Only this dependency's own GRH imports may enter its certificate.
            if own_grh == grh:
                for artifact in ("grh-modules", "grh.kernel"):
                    os.link(staging / artifact, inputs / artifact)
            else:
                deadline = time.monotonic() + seconds
                if not stage_grh(inputs, own_grh, seconds):
                    return False
                seconds = int(deadline - time.monotonic())
                if seconds < 1:
                    return False
            return certify(inputs, output, seconds, "--certify-mixed-import", name)
        return certify(inputs, output, seconds, "--certify-import", name)

    mixed_modules = {name for name in dependencies if grh.intersection(scopes[name])}
    if prepare_imports(store, staging, project, toolchain, compiled, dependencies, pinned_inputs, scopes,
                       certify_import, lim.dependency_seconds, wait=wait, mixed_modules=mixed_modules,
                       compiled_digests=compiled_digests):
        return ("--check-with-mixed" if grh else "--check-with-imports"), len(grh) + len(dependencies)
    return (None, 0) if wait else fallback


def _sanitize_tail(text, limit=500):
    cleaned = " ".join("".join(c if c.isprintable() else " " for c in (text or "")).split())
    return cleaned[-limit:] if len(cleaned) > limit else cleaned


def _run_container(flags, extra, *, capture=False, detect_oom=False, output_errors="strict",
                   on_container=None, cancelled=None):
    if cancelled is not None and cancelled.is_set():
        raise ProofCancelled("Proof verification cancelled by a newer pull request revision")
    name = f"goldbach-verify-{secrets.token_hex(8)}"
    removal = [] if detect_oom else ["--rm"]
    cmd = ["docker", "run", *removal, "--name", name, *flags, *extra]
    oom_killed = False
    with ExitStack() as cleanup:
        if on_container is not None:
            on_container(name, True)
            cleanup.callback(on_container, name, False)
        if detect_oom:
            # Docker must retain the exit state until it has been inspected.
            cleanup.callback(subprocess.run, ["docker", "rm", "-f", "-v", name],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=15)
        result = subprocess.run(cmd, stdout=subprocess.PIPE if capture else None,
                                stderr=subprocess.STDOUT if capture else None,
                                text=True, encoding="utf-8", errors=output_errors)
        if detect_oom and result.returncode == 137:
            state = subprocess.run(["docker", "inspect", "--type", "container", "--format",
                                    "{{.State.OOMKilled}}", name], capture_output=True, text=True, timeout=15)
            oom_killed = state.returncode == 0 and state.stdout.strip() == "true"
    if cancelled is not None and cancelled.is_set():
        raise ProofCancelled("Proof verification cancelled by a newer pull request revision")
    return result, oom_killed


def _compile_lean(flags, source, out, seconds, threads, *, capture=False, on_container=None, cancelled=None):
    capture = capture or failure_archive.CURRENT.get() is not None
    artifact = Path(source).with_suffix(".olean").name

    def attempt(count, budget):
        # A killed compiler can end in the middle of a UTF-8 diagnostic. Its exit state still governs the retry.
        return _run_container(flags, [
            "--mount", f"type=bind,source={out},target=/output",
            "--entrypoint", "/usr/bin/timeout", IMAGE, "--kill-after=10", str(budget),
            "/toolchain/bin/lean", f"--threads={count}", f"--tstack={LEAN_TSTACK_KB}",
            "--root=/input", "-o", f"/output/{artifact}", f"/input/{source}",
        ], capture=capture, detect_oom=count == 16, output_errors="replace",
           on_container=on_container, cancelled=cancelled)

    deadline = time.monotonic() + seconds
    result, oom_killed = failure_archive.compile_attempt(attempt, source, threads, seconds, LEAN_TSTACK_KB)
    if oom_killed:
        # Previous modules have already been moved out. Drop all partial compiler output.
        shutil.rmtree(out)
        out.mkdir()
        os.chown(out, 1000, 1000)
        remaining = int(deadline - time.monotonic())
        if remaining < 1:
            return subprocess.CompletedProcess(result.args, 124, result.stdout, result.stderr)
        logging.warning("Lean compilation of %s exhausted memory with %d threads. "
                        "Retrying with 1 thread and %ds remaining", source, threads, remaining)
        result, _ = failure_archive.compile_attempt(attempt, source, 1, remaining, LEAN_TSTACK_KB)
    return result


def compiler_flags(project, toolchain, proof, compiled, lim):
    # Resolve the search path against the prepared project cache once per build.
    lean_path = subprocess.check_output(
        [str(toolchain / "bin/lake"), "env", "printenv", "LEAN_PATH"],
        cwd=project, text=True, timeout=30,
    ).strip().replace(str(project), "/project")
    flags = [
        "--pull", "never", "--runtime", "runc",
        "--network", "none", "--read-only", "--cap-drop", "ALL",
        "--security-opt", "no-new-privileges", "--pids-limit", "128",
        "--memory", lim.memory, "--memory-swap", lim.memory, "--cpus", str(lim.cpus),
        "--ulimit", "fsize=536870912:536870912", "--ulimit", "core=0:0", "--log-driver", "none",
        "--tmpfs", "/tmp:rw,nosuid,nodev,size=256m",
        "--mount", f"type=bind,source={toolchain},target=/toolchain,readonly",
        "--mount", f"type=bind,source={project},target=/project,readonly",
        "--mount", f"type=bind,source={proof},target=/input,readonly",
        "--env", f"LEAN_PATH={lean_path}", "--env", "LEAN_SYSROOT=/toolchain",
        "--env", "PATH=/toolchain/bin:/usr/bin:/bin",
    ]
    # Only the guarded closure is visible to the submission and independent replay.
    community = compiled / "Conjectures"
    community.mkdir(parents=True, exist_ok=True)
    flags += ["--mount", f"type=bind,source={community},target=/project/.lake/build/lib/lean/Conjectures,readonly"]
    return flags


def compile_dependencies(dependencies, project, proof, compiled, pinned_inputs, scopes, lim, cache, compile_module):
    """Stage guarded community modules under the same content keys for CI and prewarming."""
    keys = {}
    compiled_digests = {}
    for name in dependencies:
        source = module_path(name)
        content = (project / source).read_bytes()
        (proof / source).parent.mkdir(parents=True, exist_ok=True)
        (proof / source).write_bytes(content)
        scope = scopes.get(name)
        threads = min(lim.cpus, module_threads(scope, lim.cpus))
        if cache is None:
            compile_module(source, lim.dependency_seconds, threads)
            continue
        keys[name] = compiled_key(pinned_inputs, scope, name, content, keys)
        artifact = compiled / Path(source).with_suffix(".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        compiled_digests[name] = compile_cached(cache, name, keys[name], artifact,
                                              lambda: compile_module(source, lim.dependency_seconds, threads))
    return keys, compiled_digests


def verify(file, work, project, toolchain, ownership_check, *, on_container=None, cancelled=None,
           leck_admission=None, resource_cap=None):
    kind = mode_for(work)
    engine = os.environ.get("GOLDBACH_SOURCE_JUDGE", "checklemma")
    if engine not in {"checklemma", "shadow", "compare", "leck"}:
        raise ValueError("Unknown source judge")
    preparation_started = time.monotonic()
    check_cache(project, work)
    lim = limits(work)
    if resource_cap:
        cpus, gib = resource_cap
        if cpus < 1 or gib < 1:
            raise ValueError("Invalid replay resource cap")
        lim.cpus = min(cpus, lim.cpus)
        lim.memory = f"{min(gib, int(lim.memory.removesuffix('g')))}g"
    dependencies = (work / "outside-build-order.txt").read_text().splitlines()
    failure_archive.note("source_verification", engine=engine, runtime="runc", compiler_image=IMAGE,
                         limits=vars(lim), dependencies=dependencies, mode=kind)
    if any(not PROOF_MODULE.fullmatch(name) for name in dependencies):
        raise ValueError("Invalid outside dependency module")
    module = (work / "pr.module").read_text().strip()
    leaf = module_path(module)
    if not PROOF_MODULE.fullmatch(module) or file != "lean/" + leaf:
        raise ValueError("Invalid registered proof module or path")
    proof = work / "source"
    manifest_path = work / "manifest.json"
    files = json.loads(manifest_path.read_bytes()) if manifest_path.is_file() else []
    bundle = len(files) > 1
    if not files:
        (proof / leaf).parent.mkdir(parents=True)
        (proof / leaf).write_bytes((work / "proof.lean").read_bytes())
    if bundle:
        order = (work / "submission-build-order.txt").read_text().splitlines()
        if order[-1:] != [module] or any(not PROOF_MODULE.fullmatch(name) for name in order):
            raise ValueError("Invalid submission build order")
    else:
        order = [module]
    (proof / "statement.txt").write_bytes((work / "statement.txt").read_bytes())
    out = work / "build"
    out.mkdir()
    os.chown(out, 1000, 1000)
    marker = work / "marker"
    marker.touch()

    compiled = work / "compiled"
    flags = compiler_flags(project, toolchain, proof, compiled, lim)

    def run_sandbox(extra, *, capture=False):
        result, _ = _run_container(flags, extra, capture=capture, on_container=on_container, cancelled=cancelled)
        return result

    scopes = pinned_scopes(work)
    timeout_reason = f"REJECTED (timeout): Lean compilation exceeded the {lim.submission_seconds // 60}-minute time limit"

    def compile_module(source, seconds, threads, *, submission=False):
        artifact = Path(source).with_suffix(".olean").name
        result = _compile_lean(flags, source, out, seconds, threads, capture=submission,
                               on_container=on_container, cancelled=cancelled)
        if submission and result.returncode != 0:
            logging.warning("Submission compilation exited %s for %s: %s",
                            result.returncode, source, _sanitize_tail(result.stdout, 800))
            if result.returncode == 124:
                raise ProofRejected(timeout_reason)
            if result.returncode == 137:
                raise ProofRejected(f"REJECTED (memory): Lean compilation exceeded the {lim.memory} memory or time limit")
            if result.returncode == 153:
                raise ProofRejected("REJECTED (fsize): Lean compilation exceeded the 512 MiB output file limit")
            out_stripped = (result.stdout or "").lstrip()
            is_docker_err = out_stripped.startswith(("docker:", "Error response from daemon:", "Unable to find image"))
            if result.returncode == 1 and re.search(
                    rf"^/input/{re.escape(source)}:[0-9]+:[0-9]+: error(?:\[[^]]+\])?:",
                    result.stdout or "", re.MULTILINE):
                raise ProofRejected("Lean reported a compilation error in the submitted file")
            if result.returncode == 1 and not is_docker_err:
                short = _sanitize_tail(result.stdout, 400)
                detail = f": {short}" if short else ""
                raise ProofRejected(f"REJECTED (compile): Lean exited with status 1{detail}")
            if result.returncode == 2 and not is_docker_err:
                short = _sanitize_tail(result.stdout, 400)
                detail = f": {short}" if short else ""
                raise ProofRejected(f"REJECTED (compiler-abort): Lean exited with status 2{detail}")
            if result.returncode in COMPILER_SIGNAL_EXITS and not is_docker_err:
                sig_name = COMPILER_SIGNAL_EXITS[result.returncode]
                short = _sanitize_tail(result.stdout, 400)
                detail = f": {short}" if short else ""
                raise ProofRejected(
                    f"REJECTED (compiler-abort): Lean terminated by {sig_name} (exit {result.returncode}){detail}"
                )
        result.check_returncode()
        subprocess.run([
            "bash", str(ownership_check), str(out), str(marker), str(out / artifact), "0", "1000",
        ], check=True, timeout=30)
        destination = (work / "submission.olean" if submission and source == leaf
                       else compiled / Path(source).with_suffix(".olean"))
        destination.parent.mkdir(parents=True, exist_ok=True)
        (out / artifact).replace(destination)

    cache_dir = os.environ.get("GOLDBACH_LEAN_DEP_CACHE")
    cache = Path(cache_dir) if cache_dir else None
    pinned_inputs = PinnedInputs.read(project, work, cache) if cache else None
    keys, compiled_digests = compile_dependencies(dependencies, project, proof, compiled, pinned_inputs,
                                                  scopes, lim, cache, compile_module)
    # Expose each auxiliary to its importers as it is built. Keep the entry out of the
    # read-only module tree until the dependency certifier has finished.
    leaf_scope = scopes.get(module)
    leaf_started = time.monotonic()
    deadline = leaf_started + lim.submission_seconds
    for name in order:
        budget = int(deadline - time.monotonic()) if bundle else lim.submission_seconds
        if budget < 1:
            raise ProofRejected(timeout_reason)
        threads = min(lim.cpus, module_threads(scopes.get(name), lim.cpus))
        compile_module(module_path(name), budget, threads, submission=True)
    reference_started = time.monotonic()
    if bundle and reference_started >= deadline:
        raise ProofRejected(timeout_reason)
    if engine != "checklemma":
        from leck_source import log_event
        log_event("sealed", module=module, kind=kind, engine=engine, community_modules=len(dependencies),
                  prepare_and_dependencies_seconds=round(leaf_started - preparation_started, 2),
                  target_compile_seconds=round(reference_started - leaf_started, 2))
    leaf_artifact = compiled / Path(leaf).with_suffix(".olean")
    checker = "/project/.lake/build/bin/checklemma"
    entry = ["--entrypoint", "/usr/bin/timeout", IMAGE, "--kill-after=10"]

    def certify(inputs, output, seconds, *args):
        result = run_sandbox([
            "--mount", f"type=bind,source={inputs},target=/replay-in,readonly",
            "--mount", f"type=bind,source={output},target=/replay-out",
            *entry, str(seconds), checker, *args,
        ], capture=True)
        if result.returncode:
            logging.info("Could not certify %s (exit %d): %s", args, result.returncode,
                         (result.stdout or "").strip().split("\n")[-1][:300])
        return result.returncode == 0

    with ExitStack() as cleanup:
        cached_args = []
        mounts = []
        replay_mode = os.environ.get("GOLDBACH_KERNEL_REPLAY", "on")
        grh = grh_reached(work)
        if not bundle and engine != "leck" and cache and (dependencies or grh) and replay_mode in {"on", "shadow"}:
            try:
                replay_inputs = pinned_inputs
                replay_dependencies = dependencies
                actual = work / "submission-outside-imports.json"
                if leaf_scope is not None and actual.is_file():
                    used = set(json.loads(actual.read_bytes()))
                    if not used.issubset(dependencies):
                        raise ValueError("Unlisted community module in submission closure")
                    replay_dependencies = [n for n in dependencies if n in used]
                    replay_inputs = PinnedInputs(pinned_inputs.locks, {n: pinned_inputs.modules[n] for n in leaf_scope})
                staging = Path(cleanup.enter_context(tempfile.TemporaryDirectory(dir=cache))) / "imports"
                option, count = stage_source_replay(cache / "kernel-v1", staging, work, project, toolchain,
                                                    compiled, replay_dependencies, replay_inputs, lim, certify,
                                                    compiled_digests=compiled_digests)
                if option:
                    mounts = ["--mount", f"type=bind,source={staging},target=/replay-in,readonly"]
                    cached_args = [option]
            except (OSError, ValueError, KeyError) as err:
                logging.warning("Cannot prepare kernel cache; using full replay: %s", err)
        leaf_artifact.parent.mkdir(parents=True, exist_ok=True)
        (work / "submission.olean").replace(leaf_artifact)

        def check(options):
            return run_sandbox([
                *(mounts if options else []), *entry, str(lim.kernel_seconds), checker, *options,
                module, "/input/statement.txt", kind,
            ], capture=True)

        started = time.monotonic()
        verification = check(cached_args) if engine != "leck" else None
        if cached_args == ["--check-with-mixed"] and verification.returncode == 4:
            # A community delta may be unusable while the GRH-only path still works.
            logging.warning(
                "Kernel cache --check-with-mixed returned 4 for %s (%.1fs), retrying --check-with-grh: %s",
                module, time.monotonic() - started, _sanitize_tail(verification.stdout, 400),
            )
            cached_args = ["--check-with-grh"]
            count = sum(bool(GRH_MODULE.fullmatch(n)) for n in replay_inputs.modules)
            started = time.monotonic()
            verification = check(cached_args)
        if cached_args:
            cached_seconds = time.monotonic() - started
            if replay_mode == "shadow" or verification.returncode not in {0, 1, 124, 137}:
                if replay_mode != "shadow":
                    logging.warning(
                        "Kernel cache %s unavailable for %s (rc=%s, %.1fs), falling back to full replay: %s",
                        cached_args, module, verification.returncode, cached_seconds,
                        _sanitize_tail(verification.stdout, 500),
                    )
                cached = verification
                started = time.monotonic()
                verification = check([])
                if replay_mode == "shadow":
                    match = replay_signature(cached) == replay_signature(verification)
                    print(f"Kernel replay shadow {module} match={match} cached={cached_seconds:.1f}s "
                          f"full={time.monotonic() - started:.1f}s", flush=True)
            else:
                logging.info("Kernel replay reused %d imports of %s in %.1fs",
                             count, module, cached_seconds)

    def read_source(name):
        return trusted_source(project, name).read_bytes()

    proof_bytes = (proof / leaf).read_bytes()
    def legacy_manifest():
        return verifier_manifest(verification, module, proof_bytes, read_source, kind,
                                 seconds=lim.kernel_seconds, memory=lim.memory, work=work if bundle else None)

    if engine == "checklemma":
        manifest = legacy_manifest()
    else:
        import leck_shadow
        import leck_source
        if verification is not None:
            leck_source.log_event("reference", module=module, exit_code=verification.returncode,
                                  seconds=round(time.monotonic() - reference_started, 2))

        def native():
            try:
                config = leck_source.Config.read(cpu_limit=lim.cpus)
                failure_archive.note("leck", jobs=config.jobs, threads_per_module=1, seconds=lim.kernel_seconds,
                                     memory=lim.memory, bundle=str(config.bundle), store=str(config.store),
                                     import_snapshot=str(config.imports) if config.imports else None)
                return leck_source.judge(work, project, toolchain, kind, module, config,
                                         lim.kernel_seconds, lim.memory, marker=leck_admission, cache=cache,
                                         on_container=on_container, cancelled=cancelled)
            except leck_source.JudgeCancelled as exc:
                raise ProofCancelled("Source verification was cancelled") from exc
            except leck_source.JudgeRejected as exc:
                leck_source.log_event("rejected", module=module, kind=kind, category=leck_shadow.decision(rejected=exc)[1])
                raise
            except (leck_source.JudgeError, OSError, ValueError, KeyError) as exc:
                leck_source.log_event("incomplete", module=module, kind=kind, error=type(exc).__name__)
                raise

        def observe(expected):
            if engine == "compare":
                result = leck_shadow.compare(expected, native)
                leck_source.log_event("comparison", module=module, kind=kind, **result)
                if not result["match"]:
                    raise leck_source.JudgeError("Source judges disagree")
            else:
                try:
                    leck_shadow.submit(work, project, toolchain, kind, module, expected, lim.kernel_seconds,
                                       lim.memory, leck_admission, cpu_limit=lim.cpus)
                except Exception as exc:
                    leck_source.log_event("shadow_skipped", module=module, reason=type(exc).__name__)

        if engine == "leck":
            try:
                manifest = native()
            except leck_source.JudgeRejected as exc:
                raise ProofRejected(str(exc)) from exc
        else:
            try:
                manifest = legacy_manifest()
            except ProofRejected as exc:
                observe(leck_shadow.decision(rejected=exc))
                raise
            observe(leck_shadow.decision(manifest))
    if cache is not None and bundle:
        for name in order:
            source = Path(module_path(name))
            keys[name] = compiled_key(pinned_inputs, scopes[name], name, (proof / source).read_bytes(), keys)
            store_cached(cache, name, keys[name], compiled / source.with_suffix(".olean"))
    if (not bundle and cache is not None and kind == "check"
            and not module.startswith("Conjectures.Cuts.Assembly")
            and all(name.decode("ascii") in keys for name in OUTSIDE_IMPORT.findall(proof_bytes))):
        leaf_kproof = out / Path(leaf).with_suffix(".kproof").name
        if leaf_artifact.is_file():
            build_key = compiled_key(pinned_inputs, leaf_scope, module, proof_bytes, keys)
            # A previous submission may have won the same build key with different
            # compiler output. Bind this export to the exact leaf we just checked.
            leaf_digest = file_digest(leaf_artifact)
            store_cached(cache, module, build_key, leaf_artifact, digest=leaf_digest)
            exports = {}
            for name in dependencies:
                path = Path(module_path(name))
                exports[name] = export_key(pinned_inputs, scopes.get(name), name,
                                           (project / path).read_bytes(), compiled_digests[name], exports)
            exact_key = export_key(pinned_inputs, leaf_scope, module, proof_bytes, leaf_digest, exports)
            suffix = kproof_suffix(project)
            if any((cache / (k + suffix)).is_file() for k in (exact_key, migrated_export_key(build_key, exact_key))):
                return manifest
            export = run_sandbox([
                "--mount", f"type=bind,source={out},target=/output",
                "--entrypoint", "/usr/bin/timeout", IMAGE, "--kill-after=10", str(lim.export_seconds),
                "/project/.lake/build/bin/checklemma", "--export-kproof", module, f"/output/{leaf_kproof.name}",
            ], capture=True)
            if export.returncode == 0 and leaf_kproof.is_file():
                subprocess.run([
                    "bash", str(ownership_check), str(out), str(marker), str(leaf_kproof), "0", "1000",
                ], check=True, timeout=30)
                store_cached(cache, module, exact_key, leaf_kproof, suffix=suffix)
            leaf_kproof.unlink(missing_ok=True)
    return manifest


class KProofWorker:
    """Persistent CheckLemma --serve-kproof worker for fast Stage-1 kernel verification."""

    def __init__(self, stage_root=None):
        self._lock = Lock()
        self._proc = None
        self._container_name = None
        self._project_key = None
        self._requests = 0
        self._started_at = 0.0
        self._stage_root_arg = Path(stage_root) if stage_root else None
        self.stage_root = None

    def _ensure_stage_root(self):
        if self.stage_root is not None and self.stage_root.is_dir():
            return self.stage_root
        if self._stage_root_arg is not None:
            try:
                self._stage_root_arg.mkdir(mode=0o755, parents=True, exist_ok=True)
                os.chmod(self._stage_root_arg, 0o755)
                self.stage_root = self._stage_root_arg
                return self.stage_root
            except OSError:
                pass
        self.stage_root = Path(tempfile.mkdtemp(prefix="goldbach-kproof-stage-"))
        os.chmod(self.stage_root, 0o755)
        return self.stage_root

    def _stop_locked(self):
        proc, name = self._proc, self._container_name
        self._proc = None
        self._container_name = None
        self._project_key = None
        self._requests = 0
        if proc is not None:
            try:
                if proc.stdin:
                    proc.stdin.write(b"QUIT\n")
                    proc.stdin.flush()
            except OSError:
                pass
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=3)
            finally:
                for stream in (proc.stdin, proc.stdout, proc.stderr):
                    if stream:
                        with suppress(BrokenPipeError):
                            stream.close()
        if name:
            subprocess.run(
                ["docker", "rm", "-f", name],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=15,
            )

    def close(self):
        with self._lock:
            self._stop_locked()

    @staticmethod
    def _read_line(stdout_fd, buf, deadline):
        while b"\n" not in buf:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("Timed out waiting for CheckLemma kproof daemon")
            with selectors.DefaultSelector() as sel:
                sel.register(stdout_fd, selectors.EVENT_READ)
                if not sel.select(remaining):
                    raise TimeoutError("Timed out waiting for CheckLemma kproof daemon")
            chunk = os.read(stdout_fd, 65536)
            if not chunk:
                raise RuntimeError("CheckLemma kproof daemon closed stdout unexpectedly")
            buf.extend(chunk)
        idx = buf.index(b"\n")
        line = bytes(buf[:idx]).decode("utf-8", errors="replace")
        del buf[:idx + 1]
        return line

    def _ensure_started_locked(self, project, toolchain, memory="16g", cpus=PROOF_CPUS):
        checklemma = project / ".lake/build/bin/checklemma"
        stat = checklemma.stat()
        # Proof-only snapshots share the pinned context. A new checker, dependencies or
        # resource class requires a fresh daemon, even when the binary is hard-linked.
        key = (str(toolchain), stat.st_ino, stat.st_mtime_ns, stat.st_size,
               snapshot_generation(project.parent), memory, cpus)
        now = time.monotonic()
        if (self._proc is not None and self._proc.poll() is None
                and self._project_key == key and self._requests < KPROOF_MAX_REUSE
                and now - self._started_at < KPROOF_MAX_AGE_SECONDS):
            return
        self._stop_locked()
        lean_path = subprocess.check_output(
            [str(toolchain / "bin/lake"), "env", "printenv", "LEAN_PATH"],
            cwd=project, text=True, timeout=30,
        ).strip().replace(str(project), "/project")
        name = f"goldbach-kproof-{secrets.token_hex(8)}"
        cmd = [
            "docker", "run", "-i", "--rm", "--name", name, "--pull", "never", "--runtime", "runc",
            "--network", "none", "--read-only", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", "--pids-limit", "128",
            "--memory", memory, "--memory-swap", memory, "--cpus", str(cpus),
            "--ulimit", "core=0:0", "--log-driver", "none",
            "--tmpfs", "/tmp:rw,nosuid,nodev,size=128m",
            "--mount", f"type=bind,source={toolchain},target=/toolchain,readonly",
            "--mount", f"type=bind,source={project},target=/project,readonly",
            "--mount", f"type=bind,source={self.stage_root},target=/stage,readonly",
            "--env", f"LEAN_PATH={lean_path}", "--env", "LEAN_SYSROOT=/toolchain",
            "--env", "PATH=/toolchain/bin:/usr/bin:/bin",
            IMAGE, "/project/.lake/build/bin/checklemma", "--serve-kproof",
        ]
        proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        buf = bytearray()
        try:
            ready = self._read_line(proc.stdout.fileno(), buf, time.monotonic() + 60.0)
            if ready.strip() != "READY":
                raise RuntimeError(f"Unexpected kproof daemon greeting: {ready!r}")
        except BaseException:
            proc.kill()
            subprocess.run(["docker", "rm", "-f", name], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=15)
            raise
        self._proc = proc
        self._container_name = name
        self._project_key = key
        self._requests = 0
        self._started_at = time.monotonic()
        self._stdout_buf = buf

    @staticmethod
    def prepare_dependencies(dependencies, work, project, toolchain, ownership_check, req_dir, *, warm=False):
        if not dependencies and not warm:
            return []
        lim = limits(work)
        lean_path = subprocess.check_output(
            [str(toolchain / "bin/lake"), "env", "printenv", "LEAN_PATH"],
            cwd=project, text=True, timeout=30,
        ).strip().replace(str(project), "/project")
        proof = work / "kproof-deps-src"
        compiled = work / "kproof-deps-compiled"
        out = work / "kproof-deps-out"
        proof.mkdir(exist_ok=True)
        out.mkdir(exist_ok=True)
        os.chown(out, 1000, 1000)
        marker = work / "kproof-marker"
        marker.touch()
        compiler_flags = [
            "--pull", "never", "--runtime", "runc",
            "--network", "none", "--read-only", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", "--pids-limit", "128",
            "--memory", lim.memory, "--memory-swap", lim.memory, "--cpus", str(lim.cpus),
            "--ulimit", "fsize=536870912:536870912", "--ulimit", "core=0:0", "--log-driver", "none",
            "--tmpfs", "/tmp:rw,nosuid,nodev,size=256m",
            "--mount", f"type=bind,source={toolchain},target=/toolchain,readonly",
            "--mount", f"type=bind,source={project},target=/project,readonly",
            "--mount", f"type=bind,source={proof},target=/input,readonly",
            "--env", f"LEAN_PATH={lean_path}", "--env", "LEAN_SYSROOT=/toolchain",
            "--env", "PATH=/toolchain/bin:/usr/bin:/bin",
        ]
        for root in ("Conjectures",):
            (compiled / root).mkdir(parents=True, exist_ok=True)
            compiler_flags += ["--mount", f"type=bind,source={compiled / root},target=/project/.lake/build/lib/lean/{root},readonly"]
        flags = ["docker", "run", "--rm", *compiler_flags, "--mount", f"type=bind,source={out},target=/output"]

        cache_dir = os.environ.get("GOLDBACH_LEAN_DEP_CACHE")
        cache = Path(cache_dir) if cache_dir else None
        pinned_inputs = PinnedInputs.read(project, work, cache) if cache else None
        scopes = pinned_scopes(work)
        keys = {}
        compiled_digests = {}
        kproof_digests = {}
        staged_deps = []
        missing_exports = []
        exports = {}
        export_suffix = kproof_suffix(project) if cache else ".kproof"
        for idx, name in enumerate(dependencies):
            source = module_path(name)
            content = (project / source).read_bytes()
            (proof / source).parent.mkdir(parents=True, exist_ok=True)
            (proof / source).write_bytes(content)
            olean_dest = compiled / Path(source).with_suffix(".olean")
            olean_dest.parent.mkdir(parents=True, exist_ok=True)
            kproof_dest = req_dir / f"dep_{idx}.kproof"
            scope = scopes.get(name)
            threads = module_threads(scope, lim.cpus)

            def build_olean(src=source, dest=olean_dest):
                art_name = Path(src).with_suffix(".olean").name
                _compile_lean(compiler_flags, src, out, lim.dependency_seconds, threads).check_returncode()
                subprocess.run([
                    "bash", str(ownership_check), str(out), str(marker), str(out / art_name), "0", "1000",
                ], check=True, timeout=30)
                (out / art_name).replace(dest)

            def build_kproof(mod_name=name, kp_dest=kproof_dest):
                kp_name = kp_dest.name
                subprocess.run([
                    *flags, "--entrypoint", "/usr/bin/timeout", IMAGE, "--kill-after=10", str(lim.export_seconds),
                    "/project/.lake/build/bin/checklemma", "--export-kproof", mod_name, f"/output/{kp_name}",
                ], check=True)
                subprocess.run([
                    "bash", str(ownership_check), str(out), str(marker), str(out / kp_name), "0", "1000",
                ], check=True, timeout=30)
                # `out` lives under /tmp while `kp_dest` lives under /run (tmpfs);
                # use shutil.move so cross-device staging never fails with EXDEV.
                shutil.move(str(out / kp_name), str(kp_dest))
                os.chmod(kp_dest, 0o644)

            if cache is None:
                build_olean()
                build_kproof()
            else:
                keys[name] = compiled_key(pinned_inputs, scope, name, content, keys)
                compiled_digests[name] = compile_cached(cache, name, keys[name], olean_dest, build_olean)
                exports[name] = export_key(pinned_inputs, scope, name, content, compiled_digests[name], exports)
                try:
                    kproof_digests[kproof_dest] = cached_export(cache, name, exports[name], keys[name], kproof_dest,
                                                              build_kproof, export_suffix)
                except subprocess.CalledProcessError:
                    if not warm or not olean_dest.is_file():
                        raise
                    # An unsupported KProof export must not prevent source replay from
                    # using the separately compiled and ownership-checked .olean.
                    missing_exports.append(name)
                    continue
                os.chmod(kproof_dest, 0o644)
            staged_deps.append(f"/stage/{req_dir.name}/{kproof_dest.name}")
        if warm:
            def certify_source(inputs, output, seconds, *args):
                return subprocess.run([
                    *flags, "--mount", f"type=bind,source={inputs},target=/replay-in,readonly",
                    "--mount", f"type=bind,source={output},target=/replay-out",
                    "--entrypoint", "/usr/bin/timeout", IMAGE, "--kill-after=10", str(seconds),
                    "/project/.lake/build/bin/checklemma", *args,
                ]).returncode == 0

            option, _ = stage_source_replay(cache / "kernel-v1", work / "imports", work, project,
                                           toolchain, compiled, dependencies, pinned_inputs, lim, certify_source,
                                           wait=True, compiled_digests=compiled_digests)
            source_ready = bool(option)
            if missing_exports:
                raise RuntimeError("KProof export unavailable: " + ", ".join(missing_exports))
        if cache and staged_deps and (warm or os.environ.get("GOLDBACH_KERNEL_REPLAY", "on") == "on"):
            def certify(output, paths):
                # req_dir contains only the guarded exports at this point; the leaf is staged later.
                result = subprocess.run([
                    *flags, "--mount", f"type=bind,source={req_dir},target=/deps,readonly",
                    "--mount", f"type=bind,source={output},target=/replay-out",
                    "--entrypoint", "/usr/bin/timeout", IMAGE, "--kill-after=10", str(lim.dependency_seconds),
                    "/project/.lake/build/bin/checklemma", "--certify-kproof-deps",
                    *("/deps/" + Path(path).name for path in paths),
                ], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                if result.returncode:
                    logging.info("KProof dependency certification exited %d; using full replay", result.returncode)
                return result.returncode == 0

            def certify_bundle(paths):
                return prepare_kproof(cache / "kernel-v1", project, toolchain,
                                      [req_dir / Path(p).name for p in paths],
                                      lambda output: certify(output, paths), wait=warm, digests=kproof_digests)

            try:
                record = certify_bundle(staged_deps)
                if warm:
                    # For a registered module the prefix is its own ordered dependency bundle.
                    parents_ready = len(staged_deps) == 1 or certify_bundle(staged_deps[:-1])
                    if not record or not parents_ready:
                        raise RuntimeError("KProof dependency cache unavailable")
                elif record:
                    # /run and the persistent store may be on different filesystems.
                    shutil.copyfile(record, req_dir / "deps.kernel")
                    os.chmod(req_dir / "deps.kernel", 0o444)
            except (OSError, ValueError) as err:
                if warm:
                    raise
                (req_dir / "deps.kernel").unlink(missing_ok=True)
                logging.warning("Cannot prepare KProof dependency cache: %s", err)
        if warm and not source_ready:
            raise RuntimeError("source replay cache unavailable")
        return staged_deps

    def verify_kproof(self, file, work, project, toolchain, ownership_check):
        kind = mode_for(work)
        check_cache(project, work)
        lim = limits(work)
        dependencies = (work / "outside-build-order.txt").read_text().splitlines()
        if any(not PROOF_MODULE.fullmatch(name) for name in dependencies):
            raise ValueError("Invalid outside dependency module")
        module = (work / "pr.module").read_text().strip()
        leaf = module_path(module)
        if not PROOF_MODULE.fullmatch(module) or file != "lean/" + leaf:
            raise ValueError("Invalid registered proof module or path")
        leaf_kproof = work / "proof.kproof"
        if not leaf_kproof.is_file():
            raise FileNotFoundError("Missing leaf kproof file")
        leaf_size = leaf_kproof.stat().st_size
        failure_archive.note("kproof_verification", runtime="runc", image=IMAGE, bytes=leaf_size,
                             limits=vars(lim), mode=kind, dependencies=dependencies)

        stage_root = self._ensure_stage_root()
        req_dir = Path(tempfile.mkdtemp(prefix="req-", dir=stage_root))
        os.chmod(req_dir, 0o755)
        try:
            dep_container_paths = self.prepare_dependencies(
                dependencies, work, project, toolchain, ownership_check, req_dir,
            )
            stmt_stage = req_dir / "statement.txt"
            shutil.copyfile(work / "statement.txt", stmt_stage)
            os.chmod(stmt_stage, 0o644)
            leaf_stage = req_dir / "leaf.kproof"
            try:
                os.link(leaf_kproof, leaf_stage)
            except OSError:
                shutil.copyfile(leaf_kproof, leaf_stage)
            os.chmod(leaf_stage, 0o644)

            fields = [
                module,
                f"/stage/{req_dir.name}/statement.txt",
                kind,
                f"/stage/{req_dir.name}/leaf.kproof",
                ",".join(dep_container_paths),
            ]
            if (req_dir / "deps.kernel").is_file():
                fields.append(f"/stage/{req_dir.name}/deps.kernel")
            req_line = "\t".join(fields) + "\n"

            with self._lock:
                self._ensure_started_locked(project, toolchain, lim.memory, lim.cpus)
                proc = self._proc
                buf = self._stdout_buf
                self._requests += 1
                try:
                    proc.stdin.write(req_line.encode("utf-8"))
                    proc.stdin.flush()
                    deadline = time.monotonic() + lim.kproof_seconds
                    header = self._read_line(proc.stdout.fileno(), buf, deadline)
                    match = re.fullmatch(r"BEGIN_RESULT ([0-9]+) ([0-9]+)", header.strip())
                    if not match:
                        raise RuntimeError(f"Malformed kproof result header: {header!r}")
                    code, count = int(match[1]), int(match[2])
                    out_lines = [self._read_line(proc.stdout.fileno(), buf, deadline) for _ in range(count)]
                    footer = self._read_line(proc.stdout.fileno(), buf, deadline)
                    if footer.strip() != "END_RESULT":
                        raise RuntimeError(f"Malformed kproof result footer: {footer!r}")
                except TimeoutError:
                    self._stop_locked()
                    raise ProofRejected(f"REJECTED (timeout): fast kernel replay exceeded the {lim.kproof_seconds}-second limit") from None
                except BaseException:
                    self._stop_locked()
                    raise
                if leaf_size > KPROOF_LARGE_RECYCLE_BYTES or self._requests >= KPROOF_MAX_REUSE:
                    self._stop_locked()
        finally:
            shutil.rmtree(req_dir, ignore_errors=True)

        stdout_text = ("\n".join(out_lines) + "\n") if out_lines else ""
        if "KPROOF_DEPS_REUSED" in out_lines:
            logging.info("KProof replay reused %d dependencies of %s", len(dependencies), module)

        def check_rc():
            if code != 0:
                raise subprocess.CalledProcessError(code, "checklemma --serve-kproof", output=stdout_text)

        result = SimpleNamespace(returncode=code, stdout=stdout_text, check_returncode=check_rc)

        def read_source(name):
            return trusted_source(project, name).read_bytes()

        proof_bytes = (work / "proof.lean").read_bytes()
        return verifier_manifest(result, module, proof_bytes, read_source, kind,
                                 seconds=lim.kproof_seconds, memory=lim.memory)
