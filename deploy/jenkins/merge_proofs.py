"""Merge registered, independently accepted Lean proofs and publish their sources."""

import argparse
import hashlib
import json
import logging
import os
import re
import shutil
import sqlite3
import stat
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, contextmanager
from dataclasses import dataclass
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import urlopen

from desk_verdict import report_published, signed_request
from event_jobs import intake_time
from event_routes import PROOF_PATH
import proof_siblings
from github_app import APP_ID, GitHubApp, INSTALLATION_ID, RateLimited
from github_revision import REPO, SHA, pull_request
from kernel_replay_cache import inherit_proof_generation
from proof_blob import MAX_PROOF_BYTES, proof_blob
from proof_git import MainMoved, ProofGit, git_blob
from verdict_manifest import GRH_MODULE, GRH_SRC, MODULE, PROOF_MODULE, cut_goal_text, module_path

CONTENTS_WRITE = {"contents": "write", "pull_requests": "read", "checks": "write"}
TRUST_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "CheckLemma.lean")
BATCH = 16
CATALOGUES = ("research/gaps.json", "research/problems.json")
CATALOGUE_MIRROR = ".catalogue.git"
DESK_HEALTH = "https://www.movan.tech/goldbach/health"
ROOT = Path("/opt/goldbach-ci")
GENERATED_MODULE = re.compile(r"Conjectures\.Cuts\.(Task|Cut|Refute)[0-9a-f]{24}")


class SkipMerge(ValueError):
    """The registered revision is no longer eligible."""


def task(base, gap_id):
    research = base / "research"
    gaps = json.loads((research / "gaps.json").read_bytes())["gaps"]
    for problem in json.loads((research / "problems.json").read_bytes()).values():
        gaps.extend(problem["gaps"])
    matches = [gap for gap in gaps if gap["id"] == gap_id]
    if len(matches) != 1 or not PROOF_MODULE.fullmatch(matches[0]["module"]):
        raise SkipMerge("No current registered community proof file")
    return matches[0]


def metadata(app, path, revision):
    if not SHA.fullmatch(revision):
        raise ValueError("Expected a full GitHub revision")
    data = app.request("GET", f"{REPO}/contents/{path}?ref={revision}")
    if not isinstance(data, dict) or data.get("type") != "file" or data.get("path") != path:
        raise ValueError("Expected a plain GitHub file")
    return data


def revision_tree(app, revision):
    if not SHA.fullmatch(revision):
        raise ValueError("Expected a full GitHub revision")
    commit = app.request("GET", f"{REPO}/git/commits/{revision}")
    tree_sha = commit["tree"]["sha"]
    if commit["sha"] != revision or not SHA.fullmatch(tree_sha):
        raise ValueError("GitHub returned a different merge base")
    tree = app.request("GET", f"{REPO}/git/trees/{tree_sha}?recursive=1")
    if tree["sha"] != tree_sha or tree["truncated"]:
        raise ValueError("GitHub did not return the complete main tree")
    return {entry["path"]: entry for entry in tree["tree"]}


def verify_dependency(tree, base, path, expected=None, additions=None):
    # A later PR can depend on a proof accepted earlier in this unpublished batch.
    mode = "100644"
    if additions is not None and path in additions:
        content = additions[path]
    else:
        source = base / path
        if path.startswith("deploy/jenkins/"):
            snapshot_mode = source.lstat().st_mode
            if not stat.S_ISREG(snapshot_mode):
                raise ValueError(f"Judge input is not a regular file in the Jenkins baseline: {path}")
            if snapshot_mode & stat.S_IXUSR:
                mode = "100755"
        content = source.read_bytes()
    if expected is not None and hashlib.sha256(content).hexdigest() != expected:
        raise ValueError(f"Verified dependency changed in the Jenkins baseline: {path}")
    entry = tree.get(path, {})
    if (entry.get("type") != "blob" or entry.get("mode") != mode
            or entry.get("sha") != git_blob(content)):
        raise ValueError(f"Verified dependency or pinned Lean input changed on main: {path}")


def manifest_hashes(record, target):
    manifest = record["manifest"]
    hashes = {}
    for item in manifest["rests_on"] + manifest["defs"]:
        module = item["module"]
        digest = item["sha256"]
        if (not MODULE.fullmatch(module) or not re.fullmatch(r"[0-9a-f]{64}", digest)
                or hashes.setdefault(module, digest) != digest):
            raise ValueError("Invalid proof dependency manifest")
    if target not in hashes:
        raise ValueError("The verified manifest does not include the target theorem")
    return hashes


def judge_files_for(record, base):
    if "source_judge" not in record["manifest"]:
        return {}
    from leck_authority import publication_files
    return publication_files(record["manifest"], base)


def current_head(pr, expected):
    return (pr["head"]["sha"] == expected
            and pr["base"]["ref"] == "main"
            and pr["base"]["repo"]["full_name"] == REPO.removeprefix("/repos/"))


def proven_content(app, path, revision, expected):
    entry = metadata(app, path, revision)
    content = proof_blob(app, entry["sha"], entry["size"])
    if hashlib.sha256(content).hexdigest() != expected:
        raise SkipMerge("The GitHub proof bytes differ from the official verdict")
    return content


def path_module(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def resolve_record_target(record, base):
    module = record.get("module", "")
    generated = GENERATED_MODULE.fullmatch(module)
    kind = record.get("kind", "prove")
    if generated:
        if generated[1] != {"prove": "Task", "cut": "Cut", "refute": "Refute"}.get(kind):
            raise SkipMerge("The verified task kind differs from its assigned module")
        gap = {"module": module, "file": "lean/" + module_path(module)}
    else:
        if kind != "prove":
            raise SkipMerge("Missing assigned module in the verdict")
        gap = task(base, record["lemma_id"])
    if "source_judge" in (record.get("manifest") or {}):
        if generated:
            from prepare_proof import generated_task
            gap = generated_task(module)["gap"]
        statement = gap["statement"]
        judge = record["manifest"]["source_judge"]
        if not isinstance(judge, dict):
            raise ValueError("Invalid source judge identity")
        if kind == "refute":
            expected = f"¬ ({statement})"
        elif kind == "cut":
            expected = cut_goal_text(record["manifest"]["children"], statement)
        else:
            expected = statement
        if (gap["id"] != record["lemma_id"] or (module and gap["module"] != module)
                or judge["statement"] != hashlib.sha256(statement.encode()).hexdigest()
                or judge["effective"] != hashlib.sha256(expected.encode()).hexdigest()):
            raise ValueError("Registered proposition changed since source verification")
    path = gap["file"]
    module = path_module(path)
    if gap["module"] != module or path != "lean/" + module_path(module):
        raise SkipMerge("The task does not map to its registered module")
    return path, module


def publish_main_check(app, commit_sha, record):
    name = "Goldbach CI / formal Lean verdict"
    external_id = f"main:authoritative:{commit_sha}:{record['run_id']}"
    if app.permissions.get("checks") != "write":
        return None
    page = 1
    while True:
        query = urlencode({"check_name": name, "app_id": APP_ID, "filter": "all", "per_page": 100, "page": page})
        checks = app.request("GET", f"{REPO}/commits/{commit_sha}/check-runs?{query}")["check_runs"]
        for item in checks:
            if (item.get("external_id") == external_id
                    and item.get("head_sha") == commit_sha
                    and (item.get("app") or {}).get("id") == APP_ID):
                return item["id"]
        if len(checks) < 100:
            break
        page += 1
    created = app.request("POST", f"{REPO}/check-runs", {
        "name": name,
        "head_sha": commit_sha,
        "external_id": external_id,
        "status": "completed",
        "conclusion": "success",
        "output": {
            "title": name,
            "summary": f"Lean verdict for {record['lemma_id']}: ACCEPTED. Task desk run {record['run_id']}.",
        },
    })
    return created["id"]


class MainView:
    """main's revision and tree, reused across the merges of one drain.

    The next publication reloads the tree whenever main moves.
    """

    def __init__(self, app):
        self.app = app
        self.revision = None
        self.entries = None

    def resolve(self):
        revision = self.app.request("GET", f"{REPO}/git/ref/heads/main")["object"]["sha"]
        if revision != self.revision:
            entries = revision_tree(self.app, revision)
            self.revision, self.entries = revision, entries
        return self


def proof_files(manifest, entry):
    """Map each published path to its verdict byte count and SHA-256."""
    closure = {item["module"]: item["sha256"] for item in manifest["rests_on"]}
    if "files" not in manifest:
        module = path_module(entry)
        return {entry: (None, closure[module])}
    files = {}
    prefix = entry.removesuffix(".lean") + "/"
    for item in manifest["files"]:
        path, size, digest = item["path"], item["bytes"], item["sha256"]
        module = path_module(path)
        if (not PROOF_PATH.fullmatch(path) or (path != entry and not path.startswith(prefix))
                or type(size) is not int or not 1 <= size <= MAX_PROOF_BYTES
                or set(item) != {"path", "bytes", "sha256"} or not re.fullmatch(r"[0-9a-f]{64}", digest)
                or closure.get(module) != digest or path in files):
            raise ValueError("Invalid submitted file in the verdict")
        files[path] = (size, digest)
    if (entry not in files or not 2 <= len(files) <= 64 or list(files) != sorted(files)
            or sum(size for size, _ in files.values()) > 8 * 1024 * 1024):
        raise ValueError("Invalid submitted file manifest")
    return files


@dataclass
class PrivateProof:
    path: str
    hashes: dict
    files: dict
    sources: dict
    author: str
    email: str
    message: str
    judge_files: dict | None = None


def prepare_private(head, record, base, submissions_dir):
    if record["verdict"] != "ACCEPTED" or record.get("head_sha") != head or not SHA.fullmatch(head):
        raise SkipMerge("No official ACCEPTED verdict for this submission")
    path, module = resolve_record_target(record, base)
    manifest = record["manifest"]
    bundle = "files" in manifest
    if bundle and (record["kind"] != "prove" or record["module"] != module):
        raise SkipMerge("Directory proof does not match the registered entry")
    hashes = manifest_hashes(record, module)
    files = proof_files(manifest, path)
    for name in files:
        del hashes[path_module(name)]
    if submissions_dir is None:
        raise ValueError("Missing submissions directory for private proof publication")
    folder = submissions_dir.resolve() / head
    sources = {}
    identity = {}
    # A restart after publishing may see a bundle that has already been cleaned.
    ticket = folder / "ticket.json"
    if bundle and folder.exists():
        canonical = json.dumps(manifest["files"], sort_keys=True, separators=(",", ":")).encode()
        if (folder / "manifest.json").read_bytes() != canonical:
            raise SkipMerge("Staged manifest differs from the official verdict")
        for name, (size, digest) in files.items():
            source = folder / name
            if source.resolve() != source or not source.is_file() or source.stat().st_size != size:
                raise SkipMerge("Invalid staged proof file")
            content = source.read_bytes()
            if len(content) != size or hashlib.sha256(content).hexdigest() != digest:
                raise SkipMerge("Staged source differs from the official verdict")
            sources[name] = content
    elif not bundle:
        source = folder / "proof.lean"
        if source.is_file() and not source.is_symlink() and ticket.is_file():
            content = source.read_bytes()
            if hashlib.sha256(content).hexdigest() == files[path][1]:
                sources[path] = content
    if sources:
        identity = json.loads(ticket.read_bytes())
    author = identity.get("handle", "contributor")
    if not isinstance(author, str) or not author.strip() or re.search(r"[\x00-\x1f<>]", author):
        raise ValueError("Invalid contributor in private submission ticket")
    uid = identity.get("github_uid")
    email = f"{uid}+{author}@users.noreply.github.com" if uid else f"{author}@users.noreply.github.com"
    message = f"Verify {record['lemma_id']} ({module})\n\nTask desk run: {record['run_id']}\nContributor: @{author}\n"
    return PrivateProof(path, hashes, files, sources, author, email, message,
                        judge_files_for(record, base))


def module_repo_path(name):
    """Repository path of a trusted module.

    The GRH adaptation is built from its own source directory, so its modules live under that
    directory instead of `lean/<module path>`.
    """
    root = GRH_SRC if GRH_MODULE.fullmatch(name) else ""
    return "lean/" + (f"{root}/{module_path(name)}" if root else module_path(name))


def dependency_paths(hashes, judge_files=None):
    return {**{"lean/" + name: None for name in TRUST_FILES},
            **{module_repo_path(name): digest for name, digest in hashes.items()}, **(judge_files or {})}


def build_private_batch(repo, app, work, base, dry_run):
    """Only return provisional outcomes once Git has accepted the whole chain."""
    parent = start = repo.fetch()
    paths = set()
    for _, proof in work:
        paths.update(proof.files)
        paths.update(dependency_paths(proof.hashes, proof.judge_files))
    entries = repo.entries(start, paths)
    staged = {}
    results = {}
    for job_id, proof in work:
        try:
            for name, digest in dependency_paths(proof.hashes, proof.judge_files).items():
                verify_dependency(entries, base, name, digest)
            if overlap := staged.keys() & proof.files.keys():
                revision, previous = staged[next(iter(overlap))]
                if previous.files != proof.files:
                    raise SkipMerge("Another verified submission occupies a proof path")
                sources = previous.sources
            elif entries.keys() & proof.files.keys():
                sources = {}
                for path, (size, digest) in proof.files.items():
                    entry = entries.get(path, {})
                    if entry.get("mode") != "100644" or entry["type"] != "blob":
                        raise SkipMerge("Incomplete or conflicting proof on main")
                    blob_size = int(repo.git("cat-file", "-s", entry["sha"]).stdout)
                    if not 1 <= blob_size <= MAX_PROOF_BYTES or (size is not None and size != blob_size):
                        raise SkipMerge("Existing proof size differs from the official verdict")
                    content = repo.git("cat-file", "blob", entry["sha"]).stdout
                    if hashlib.sha256(content).hexdigest() != digest:
                        raise SkipMerge("The registered proof path already exists on main")
                    sources[path] = content
                # The cache is shallow. Identify the commit that added the whole submission.
                commits = app.request("GET", f"{REPO}/commits?sha={start}&path={proof.path}&per_page=1")
                if not commits or not SHA.fullmatch(commits[0]["sha"]):
                    raise ValueError("Could not identify the published proof commit")
                revision = commits[0]["sha"]
                if len(sources) == 1:
                    if metadata(app, proof.path, revision)["sha"] != entries[proof.path]["sha"]:
                        raise ValueError("Could not identify the published proof commit")
                else:
                    commit = app.request("GET", f"{REPO}/commits/{revision}?per_page=100")
                    changes = {f["filename"]: (f["status"], f["sha"]) for f in commit["files"]}
                    if commit["sha"] != revision or changes != {p: ("added", entries[p]["sha"]) for p in sources}:
                        raise SkipMerge("Existing files do not match one published proof commit")
            else:
                sources = proof.sources
                if sources.keys() != proof.files.keys():
                    raise SkipMerge("Private bundle missing or different from the official verdict")
                for path, content in sources.items():
                    for ancestor in Path(path).parents:
                        entry = entries.get(str(ancestor))
                        if entry is not None and entry["type"] != "tree":
                            raise SkipMerge("The proof path has a non-directory ancestor on main")
                    existing_proof(base, path, content)
                revision = None
                if not dry_run:
                    revision = repo.append(parent, sources, proof.message, proof.author, proof.email)
                    parent = revision
                for path in sources:
                    staged[path] = revision, proof
            results[job_id] = (revision, proof.path, sources)
        except (SkipMerge, ValueError, HTTPError, URLError) as error:
            results[job_id] = error
    if parent != start:
        repo.push(parent)
    elif not dry_run and app.request("GET", f"{REPO}/git/ref/heads/main")["object"]["sha"] != start:
        raise MainMoved("main advanced while reconciling existing proof paths")
    return results


def private_batch(repo, app, work, base, dry_run):
    for attempt in range(2):
        try:
            return build_private_batch(repo, app, work, base, dry_run)
        except MainMoved:
            if attempt:
                raise


@dataclass
class PreparedPR:
    path: str
    hashes: dict
    content: bytes
    merged: str | None
    judge_files: dict | None = None


def prepare_pr(app, number, head, record, base):
    if record["verdict"] != "ACCEPTED" or record["head_sha"] != head:
        raise SkipMerge("No official ACCEPTED verdict for this revision")
    path, module = resolve_record_target(record, base)
    hashes = manifest_hashes(record, module)
    expected = hashes.pop(module)
    pr = pull_request(app, number)
    judge_files = judge_files_for(record, base)
    if not current_head(pr, head):
        raise SkipMerge("The pull request head or target has changed")
    if pr["merged"]:
        commit = pr["merge_commit_sha"]
        return PreparedPR(path, hashes, proven_content(app, path, commit, expected), commit, judge_files)
    if pr["state"] != "open":
        raise SkipMerge("The pull request was closed")
    if pr["draft"] or pr["mergeable"] is False:
        raise ValueError("The pull request is a draft or has a merge conflict")
    files = app.request("GET", f"{REPO}/pulls/{number}/files?per_page=2")
    if (pr["changed_files"] != 1 or len(files) != 1 or files[0]["filename"] != path
            or files[0]["status"] != "added"):
        # The files endpoint follows the live PR. A changed head requires a fresh read.
        if not current_head(pull_request(app, number), head):
            raise ValueError("The pull request changed during preflight")
        raise SkipMerge("The pull request must add only the registered Lean file")
    return PreparedPR(path, hashes, proven_content(app, path, head, expected), None, judge_files)


def merge(app, number, head, record, base, *, dry_run=False, view=None, prepared=None, additions=None):
    prepared = prepared or prepare_pr(app, number, head, record, base)
    path, content = prepared.path, prepared.content
    view = (view or MainView(app)).resolve()
    if prepared.merged:
        entry = view.entries.get(path, {})
        if entry.get("mode") != "100644" or entry.get("sha") != git_blob(content):
            raise SkipMerge("The merged proof differs from main")
        for name, digest in dependency_paths(prepared.hashes, prepared.judge_files).items():
            verify_dependency(view.entries, base, name, digest, additions)
        return prepared.merged, path, content
    # PR metadata and proof bytes can be prefetched. Check mutable main at publication.
    base_revision, tree = view.revision, view.entries
    if path in tree:
        raise SkipMerge("The registered proof path already exists on main")
    for name, digest in dependency_paths(prepared.hashes, prepared.judge_files).items():
        verify_dependency(tree, base, name, digest, additions)
    if dry_run:
        return None, path, content

    latest = pull_request(app, number)
    if not current_head(latest, head) or latest["state"] != "open" or latest["draft"]:
        raise ValueError("The pull request changed before its merge")
    if app.request("GET", f"{REPO}/git/ref/heads/main")["object"]["sha"] != base_revision:
        raise ValueError("main advanced while verifying the merge base")
    result = app.request("PUT", f"{REPO}/pulls/{number}/merge",
                         {"sha": head, "merge_method": "squash"})
    if not result.get("merged") or not SHA.fullmatch(result.get("sha", "")):
        raise ValueError("GitHub did not merge the exact verified revision")
    if metadata(app, path, result["sha"])["sha"] != git_blob(content):
        raise ValueError("GitHub merge did not preserve the verified source")
    revision = result["sha"]
    commit = app.request("GET", f"{REPO}/git/commits/{revision}")
    if commit["sha"] != revision:
        raise ValueError("GitHub returned a different squash commit")
    if [parent["sha"] for parent in commit["parents"]] == [base_revision]:
        tree[path] = {"type": "blob", "mode": "100644", "sha": git_blob(content)}
    else:
        # GitHub may have picked up a concurrent push after our last main check.
        tree = revision_tree(app, revision)
        for name, digest in dependency_paths(prepared.hashes, prepared.judge_files).items():
            verify_dependency(tree, base, name, digest, additions)
    view.revision, view.entries = revision, tree
    return revision, path, content


@contextmanager
def snapshot_for(store, base, revision, *, proof_only=False, catalogue_only=False):
    with tempfile.TemporaryDirectory(prefix="stage-", dir=store) as folder:
        snapshot = Path(folder) / "base"
        subprocess.run(["cp", "-al", base, snapshot], check=True, timeout=90)
        yield snapshot
        target = store / f"{revision}-{Path(folder).name}"
        if proof_only or catalogue_only:
            try:
                inherit_proof_generation(base, snapshot, target)
            except OSError as exc:
                if catalogue_only:
                    raise  # Retry on the next poll with the old catalogue still active.
                logging.warning("New snapshot will start with a cold kernel cache: %s", exc)
        link = Path(folder) / "current"
        link.symlink_to(target)
        snapshot.rename(target)
        try:
            os.replace(link, store / "current")
        except OSError:
            # Let TemporaryDirectory reclaim the unpublished copy if switching failed.
            target.rename(snapshot)
            raise


def existing_proof(base, path, content):
    for parent in Path(path).parents:
        directory = base / parent
        if directory.is_symlink() or (directory.exists() and not directory.is_dir()):
            raise ValueError("Invalid parent directory for trusted proof")
    previous = base / path
    exists = previous.exists()
    if previous.is_symlink() or (exists and (not previous.is_file() or previous.read_bytes() != content)):
        raise ValueError("Refusing to overwrite an existing trusted proof")
    return exists


class ProofSnapshot:
    """Collect verified changes for a single atomic switch of the trusted baseline."""

    def __init__(self, base):
        self.base = base
        self.additions = {}
        self.verified = None
        self.revision = None

    def add(self, revision, sources):
        if not SHA.fullmatch(revision or ""):
            raise ValueError("Expected the exact published Git revision")
        if self.verified is None:
            registry = self.base / "verified-imports.json"
            self.verified = json.loads(registry.read_bytes()) if registry.exists() else {}
        additions = {}
        verified = {}
        for path, content in sources.items():
            if not PROOF_PATH.fullmatch(path):
                raise ValueError("Invalid verified module path")
            if path in self.additions:
                if self.additions[path] != content:
                    raise ValueError("Conflicting verified sources for the same path")
                continue
            exists = existing_proof(self.base, path, content)
            module = path_module(path)
            digest = hashlib.sha256(content).hexdigest()
            if exists and self.verified.get(module) == digest:
                continue
            if not exists:
                additions[path] = content
            verified[module] = digest
        if verified:
            self.additions.update(additions)
            self.verified.update(verified)
            self.revision = revision

    def publish(self, store):
        if self.revision is None:
            return
        with snapshot_for(store, self.base, self.revision, proof_only=True) as snapshot:
            for path, content in self.additions.items():
                target = snapshot / path
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as source:
                    source.write(content)
            # Copied files are hard-linked to the active baseline. Replace both inodes.
            index = snapshot / "verified-imports.json"
            index.unlink(missing_ok=True)
            index.write_text(json.dumps(self.verified, sort_keys=True, indent=2) + "\n", encoding="ascii")
            marker = snapshot / "PROOF_MERGE_REVISION"
            marker.unlink(missing_ok=True)
            marker.write_text(self.revision + "\n", encoding="ascii")


def catalogue_sources(store, revision):
    """Read the pinned Lean inputs and catalogue files of a revision from a blobless git mirror.

    The repository archive carries the Migrated snapshot and costs about a gigabyte per
    revision, which regularly exceeds the time limit on the relay. A blobless mirror fetches
    the commit and then only the blobs this check reads.
    """
    mirror = store / CATALOGUE_MIRROR
    if not (mirror / "HEAD").exists():
        subprocess.run(["git", "init", "--quiet", "--bare", str(mirror)], check=True, timeout=60)
        for key, value in (("remote.origin.url", ProofGit.url),
                           ("remote.origin.promisor", "true"),
                           ("remote.origin.partialclonefilter", "blob:none")):
            subprocess.run(["git", "-C", str(mirror), "config", key, value], check=True, timeout=60)
    if subprocess.run(["git", "-C", str(mirror), "cat-file", "-e", f"{revision}^{{commit}}"],
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30).returncode != 0:
        subprocess.run(["git", "-C", str(mirror), "fetch", "--quiet", "--no-tags", "--depth=1",
                        "--filter=blob:none", "origin", revision], check=True, timeout=600)
    subprocess.run(["git", "-C", str(mirror), "update-ref", "refs/catalogue/last", revision],
                   check=True, timeout=30)
    sources = {}
    for path in ["lean/" + name for name in TRUST_FILES] + list(CATALOGUES):
        result = subprocess.run(["git", "-C", str(mirror), "cat-file", "blob", f"{revision}:{path}"],
                                check=True, capture_output=True, timeout=600)
        sources[path] = result.stdout
    return sources


def sync_published_catalogue(app, store):
    with urlopen(DESK_HEALTH, timeout=10) as response:
        health = json.loads(response.read(4096))
    revision = health["catalogue_revision"]
    if health["status"] != "ok" or not SHA.fullmatch(revision or ""):
        raise ValueError("The task desk did not report a healthy catalogue revision")
    base = (store / "current").resolve(strict=True)
    marker = base / "CATALOGUE_REVISION"
    if marker.is_file() and marker.read_text().strip() == revision:
        return
    comparison = app.request("GET", f"{REPO}/compare/{revision}...main?per_page=1")
    if comparison["merge_base_commit"]["sha"] != revision:
        raise ValueError("The published catalogue is outside main history")
    checks = app.request("GET", f"{REPO}/commits/{revision}/check-runs?check_name=Goldbach+CI+%2F+catalogue+release")
    if not any(check["name"] == "Goldbach CI / catalogue release"
               and check["head_sha"] == revision and check["conclusion"] == "success"
               and check["app"]["id"] == APP_ID for check in checks["check_runs"]):
        raise ValueError("The published catalogue has no successful release check for its exact commit")
    sources = catalogue_sources(store, revision)
    with snapshot_for(store, base, revision, catalogue_only=True) as snapshot:
        for name in TRUST_FILES:
            if sources["lean/" + name] != (base / "lean" / name).read_bytes():
                raise ValueError(f"The published catalogue requires a new Lean baseline: {name}")
        for name in CATALOGUES:
            document = sources[name][:20 * 1024 * 1024]
            json.loads(document)
            destination = snapshot / name
            destination.unlink()
            destination.write_bytes(document)
        marker = snapshot / "CATALOGUE_REVISION"
        marker.unlink(missing_ok=True)
        marker.write_text(revision + "\n", encoding="ascii")
    logging.info("Published Jenkins catalogue from %s", revision)


def eligible(db, first_job_id, limit=BATCH):
    return db.execute("""SELECT j.id,j.pr,j.sha,o.payload,coalesce(m.attempts,0)
        FROM ci_jobs j JOIN desk_runs r ON r.job_id=j.id
        JOIN desk_outbox o ON o.run=r.run_id AND o.attempt=1
        JOIN jenkins_dispatches d ON d.job_id=j.id AND d.result='SUCCESS'
        LEFT JOIN proof_merges m ON m.job_id=j.id
        WHERE j.kind='authoritative' AND j.pr>=0 AND j.id>=? AND o.delivered=1
          AND json_extract(o.payload,'$.verdict')='ACCEPTED'
          AND (m.job_id IS NULL OR (m.state='retry' AND m.retry_at<=?))
        ORDER BY j.id LIMIT ?""", (first_job_id, int(time.time()), limit)).fetchall()


RETRY_ERRORS = (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError)


@dataclass
class Job:
    id: int
    pr: int
    head: str
    record: dict
    attempts: int


def preflight(job, app, base, submissions_dir):
    try:
        if job.pr:
            return prepare_pr(app, job.pr, job.head, job.record, base)
        return prepare_private(job.head, job.record, base, submissions_dir)
    except RETRY_ERRORS as error:
        return error


def drain(db, app, store, first_job_id, *, dry_run=False, submissions_dir=None, desk_url=None, desk_secret=None):
    if not dry_run:
        proof_siblings.initialize(db)
    db.execute("""CREATE TABLE IF NOT EXISTS proof_merges (
        job_id INTEGER PRIMARY KEY, state TEXT NOT NULL, revision TEXT,
        attempts INTEGER NOT NULL, retry_at INTEGER NOT NULL)""")
    jobs = [Job(job_id, pr, head, json.loads(payload), attempts)
            for job_id, pr, head, payload, attempts in eligible(db, first_job_id)]
    # Gate before any preflight or batch push. Never publish a shared proof during its grace period.
    if db.execute("SELECT 1 FROM sqlite_master WHERE name='reward_intake'").fetchone():
        ready_jobs = []
        for job in jobs:
            if not job.pr and db.execute("SELECT 1 FROM reward_intake WHERE shared=1 AND submission=?", (job.head,)).fetchone():
                try:
                    if not desk_url or not desk_secret:
                        raise ValueError("Missing Desk credentials for publication window")
                    result = signed_request(desk_url.rstrip("/") + "/publication-window", desk_secret,
                        json.dumps({"gap": job.record["lemma_id"], "run_id": job.record["run_id"]}).encode())
                    wait = result["wait_seconds"]
                    cutoff = result.get("intake_closes_at", result["closes_at"])
                    if type(wait) is not int or wait < 0 or type(cutoff) is not int or type(result.get("canonical")) is not bool:
                        raise ValueError("Invalid publication window")
                    # Fence the intake clock before making source public, even if the hosts' clocks differ.
                    if not wait:
                        if dry_run:
                            wait = max(0, cutoff - int(time.time()))
                        else:
                            with db:
                                wait = max(0, cutoff - intake_time(db))
                except (OSError, ValueError, KeyError, TypeError, RuntimeError) as error:
                    logging.warning("Publication window unavailable for %s: %s", job.id, error)
                    wait = 60
                if not wait and not result["canonical"]:
                    if not dry_run:
                        record_result(db, job, submissions_dir, None, error=SkipMerge("Pool opener publishes the canonical source"))
                    continue
                if wait:
                    if not dry_run:
                        with db:
                            db.execute("INSERT OR REPLACE INTO proof_merges VALUES (?, 'retry',NULL,?,?)",
                                       (job.id, job.attempts, int(time.time()) + wait))
                    continue
            ready_jobs.append(job)
        jobs = ready_jobs
    if not jobs:
        return
    base = (store / "current").resolve(strict=True)
    with ThreadPoolExecutor(max_workers=BATCH) as pool:
        futures = [pool.submit(preflight, job, app, base, submissions_dir) for job in jobs]
        prepared = {job.id: future.result() for job, future in zip(jobs, futures)}

    # Only move uploads ahead of unrelated PRs. At a colliding path or a dependency
    # on an earlier PR, finish this prefix and pick up the rest in the next batch.
    pr_paths = set()
    uploads = []
    for index, job in enumerate(jobs):
        item = prepared[job.id]
        if isinstance(item, PreparedPR):
            pr_paths.add(item.path)
        elif isinstance(item, PrivateProof):
            if pr_paths.intersection(item.files) or pr_paths.intersection(dependency_paths(item.hashes, item.judge_files)):
                jobs = jobs[:index]
                break
            uploads.append((job.id, item))
    if uploads:
        try:
            with tempfile.TemporaryDirectory(prefix="proof-index-") as temp:
                cache = (Path(temp) if dry_run else store) / ".publication.git"
                repo = ProofGit(cache, Path(temp) / "index", app)
                prepared.update(private_batch(repo, app, uploads, base, dry_run))
        except RETRY_ERRORS as error:
            # A push may have succeeded even if the response was lost. Keep all bundles.
            prepared.update((job_id, error) for job_id, _ in uploads)

    view = MainView(app)
    snapshot = ProofSnapshot(base)
    ready = []
    cooldown = None
    for job in jobs:
        revision = None
        try:
            result = prepared[job.id]
            if isinstance(result, Exception):
                raise result
            if job.pr:
                result = merge(app, job.pr, job.head, job.record, base, dry_run=dry_run, view=view, prepared=result,
                               additions=snapshot.additions)
                revision, path, content = result
                sources = {path: content}
            else:
                revision, path, sources = result
            if dry_run:
                print(f"Verified {job.pr or job.head} for publication: {path}", flush=True)
                continue
            snapshot.add(revision, sources)
            ready.append((job, (revision, path, sources[path])))
        except RateLimited as error:
            cooldown = error
            break
        except RETRY_ERRORS as error:
            if not dry_run:
                record_result(db, job, submissions_dir, revision, error=error)

    # No successful receipt, sibling cleanup or bundle removal precedes the switch.
    try:
        snapshot.publish(store)
    except RETRY_ERRORS as error:
        for job, (revision, _, _) in ready:
            record_result(db, job, submissions_dir, revision, error=error)
        if cooldown:
            raise cooldown
        return

    for job, (revision, path, content) in ready:
        if not job.pr:
            if cooldown:
                continue  # Recover the published commit and finish the receipt after the cooldown.
            try:
                check_id = publish_main_check(app, revision, job.record)
                if desk_url and desk_secret:
                    report_published(desk_url, desk_secret, run_id=job.record["run_id"],
                                     gap=job.record["lemma_id"], commit_sha=revision, check_id=check_id)
            except RateLimited as error:
                cooldown = error
                continue
            except RETRY_ERRORS as error:
                record_result(db, job, submissions_dir, revision, error=error)
                continue
        record_result(db, job, submissions_dir, revision, path, content)
    if cooldown:
        raise cooldown


def record_result(db, job, submissions_dir, revision, path=None, content=None, *, error=None):
    retry_at = 0
    if error is None:
        state = "merged"
        logging.info("%s %s proof source published at %s",
                     "PR" if job.pr else "Private submission", job.pr or job.head, revision)
    elif isinstance(error, SkipMerge):
        state = "skipped"
        logging.info("Submission %s: %s", job.pr or job.head, error)
    else:
        state = "retry"
        retry_at = int(time.time()) + min(3600, 60 * 2 ** min(6, job.attempts))
        reason = f"HTTP {error.code}" if isinstance(error, HTTPError) else str(error)
        logging.warning("Submission %s: %s", job.pr or job.head, reason)
    with db:
        db.execute("INSERT OR REPLACE INTO proof_merges VALUES (?,?,?,?,?)",
                   (job.id, state, revision, job.attempts + 1, retry_at))
        if state == "merged" and job.record.get("kind", "prove") == "prove":
            proof_siblings.enqueue(db, job.id, proof_siblings.Publication(
                job.record["lemma_id"], job.record["run_id"], path, git_blob(content), revision))
    if not job.pr and state in ("merged", "skipped") and submissions_dir and SHA.fullmatch(job.head):
        shutil.rmtree(submissions_dir / job.head, ignore_errors=True)


SNAPSHOT_NAME = re.compile(r"^[0-9a-f]{40}-stage-[A-Za-z0-9_-]+$")


def prune_snapshots(store, *, keep_recent=32, min_age_seconds=3 * 3600, max_delete=25, now=None):
    current_link = store / "current"
    if not current_link.exists():
        return 0
    active = current_link.resolve(strict=True)
    timestamp = time.time() if now is None else now
    snapshots = []
    for entry in store.iterdir():
        if not SNAPSHOT_NAME.fullmatch(entry.name) or entry.is_symlink():
            continue
        try:
            stat = entry.stat()
            if not entry.is_dir() or entry.resolve() == active:
                continue
        except OSError:
            continue
        snapshots.append((stat.st_mtime, entry))
    snapshots.sort(key=lambda item: item[0], reverse=True)
    expired = [entry for mtime, entry in snapshots[keep_recent:] if timestamp - mtime >= min_age_seconds]
    removed = 0
    for entry in reversed(expired):
        if removed >= max_delete:
            break
        try:
            shutil.rmtree(entry)
            removed += 1
        except OSError as error:
            logging.warning("Could not remove old proof snapshot %s: %s", entry.name, error)
    if removed:
        logging.info("Pruned %s expired proof snapshots from %s", removed, store)
    return removed


def run_batch(args):
    permissions = {"contents": "read", "pull_requests": "read"} if args.dry_run else CONTENTS_WRITE
    app = GitHubApp(args.private_key, permissions=permissions, request_interval=0.35, parallel_reads=True)
    if not args.dry_run:
        installation = app.app_request("GET", f"/app/installations/{INSTALLATION_ID}")
        if installation["permissions"].get("contents") != "write":
            logging.info("Waiting for GitHub installation Contents write approval")
            return
        if installation["permissions"].get("checks") != "write":
            app = GitHubApp(args.private_key, permissions={
                "contents": "write", "pull_requests": "read",
            }, request_interval=0.35, parallel_reads=True)
    submissions_dir = Path(os.environ.get(
        "GOLDBACH_SUBMISSIONS_DIR",
        str(args.database.resolve().with_name("submissions")),
    ))
    desk_url = os.environ.get("GOLDBACH_DESK_URL")
    desk_secret_file = os.environ.get("GOLDBACH_DESK_SECRET_FILE")
    desk_secret = Path(desk_secret_file).read_bytes().strip() if desk_secret_file else None
    with closing(sqlite3.connect(args.database.resolve().as_uri() + "?mode=rw", uri=True, timeout=15)) as db:
        store = args.store.resolve(strict=True)
        if not args.dry_run:
            try:
                sync_published_catalogue(app, store)
            except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
                logging.warning("Catalogue sync deferred: %s", error)
        try:
            drain(
                db, app, store, args.first_job_id, dry_run=args.dry_run,
                submissions_dir=submissions_dir, desk_url=desk_url, desk_secret=desk_secret,
            )
        finally:
            if not args.dry_run:
                prune_snapshots(store)
        if not args.dry_run:
            from register_proof_imports import open_import_pr, pending_imports
            try:
                if pending_imports((store / "current").resolve(strict=True)):
                    if installation["permissions"].get("pull_requests") != "write":
                        logging.warning("Automatic import registration requires GitHub App Pull requests write")
                    else:
                        registrar = GitHubApp(args.private_key, permissions={
                            "contents": "write", "pull_requests": "write"
                        }, request_interval=0.35)
                        open_import_pr(registrar, store, ROOT, REPO, revision_tree, git_blob)
            except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
                logging.warning("Automatic import registration deferred: %s", error)
            if args.schedule_dir:
                return bool(eligible(db, args.first_job_id, limit=1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--database", required=True, type=Path)
    parser.add_argument("--private-key", required=True)
    parser.add_argument("--store", required=True, type=Path)
    parser.add_argument("--first-job-id", required=True, type=int)
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--schedule-dir", type=Path, help="Runtime directory shared with the systemd backlog trigger")
    args = parser.parse_args()
    logging.basicConfig(level=logging.INFO, format="%(message)s")
    schedule_dir = args.schedule_dir if not args.dry_run else None
    if schedule_dir:
        cooldown = schedule_dir / "cooldown"
        if cooldown.exists() and cooldown.stat().st_mtime > time.time():
            return
    try:
        if args.dry_run:
            more = run_batch(args)
        else:
            # Manual invocations and timer runs share the same Git cache, SQLite and current link.
            import fcntl
            with (args.store / ".publication.lock").open("a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                more = run_batch(args)
    except RateLimited as error:
        logging.info("GitHub requested a cooldown until %s", error.retry_at)
        if schedule_dir:
            cooldown.touch()
            os.utime(cooldown, (error.retry_at, error.retry_at))
        return
    if more and schedule_dir:
        (schedule_dir / "next").touch()


if __name__ == "__main__":
    main()
