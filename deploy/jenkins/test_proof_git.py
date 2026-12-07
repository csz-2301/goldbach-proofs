import hashlib
import json
import sqlite3
import subprocess
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import Mock, patch

from merge_proofs import PrivateProof, SkipMerge, TRUST_FILES, drain, private_batch
from proof_git import ProofGit


class ProofGitTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.base = root / "base"
        (self.base / "lean").mkdir(parents=True)
        for name in TRUST_FILES:
            (self.base / "lean" / name).write_text("pinned")
        self.remote = root / "remote.git"
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", self.remote], check=True)
        self.git("add", "lean")
        self.git("commit", "-qm", "Initial")
        self.start = self.git("rev-parse", "main").decode().strip()
        self.app = Mock()
        self.repo = ProofGit(root / "cache.git", root / "index", self.app)
        self.repo.url = self.remote.as_uri()

    def git(self, *args):
        return subprocess.check_output(["git", "--git-dir", self.remote, "--work-tree", self.base,
                                        "-c", "user.name=Test", "-c", "user.email=test@example.org", *args])

    def proof(self, number, path=None):
        content = f"-- Verified proof {number}\n".encode()
        path = path or f"lean/Conjectures/Proof{number}.lean"
        return PrivateProof(path, {}, {path: (None, hashlib.sha256(content).hexdigest())},
                            {path: content}, f"author{number}", f"{number}@example.org", f"Run {number}")

    def test_sixteen_authored_commits_one_push_and_exact_bytes(self):
        uploads = [(n, self.proof(n)) for n in range(16)]
        with patch.object(self.repo, "push", wraps=self.repo.push) as push:
            results = private_batch(self.repo, self.app, uploads, self.base, False)
        push.assert_called_once()
        self.assertEqual(self.git("rev-list", "--count", self.start + "..main").strip(), b"16")
        for n, proof in uploads:
            revision, path, sources = results[n]
            self.assertEqual(self.git("show", f"{revision}:{path}"), sources[path])
            self.assertEqual(self.git("log", "-1", "--format=%an", revision).decode().strip(), proof.author)

    def test_duplicates_share_commit_and_conflicting_source_is_skipped_after_push(self):
        proof = self.proof(1)
        conflict = self.proof(2, path=proof.path)
        result = private_batch(self.repo, self.app, [(1, proof), (2, proof), (3, conflict)], self.base, False)
        self.assertEqual(result[1], result[2])
        self.assertIsInstance(result[3], SkipMerge)
        self.assertEqual(self.git("rev-list", "--count", self.start + "..main").strip(), b"1")

    def test_racing_main_rebuilds_and_rechecks_dependencies(self):
        proof = self.proof(1)
        dependency = "Conjectures.Dependency"
        dep = self.base / "lean/Conjectures/Dependency.lean"
        dep.parent.mkdir()
        dep.write_bytes(b"old")
        self.git("add", "lean")
        self.git("commit", "-qm", "Dependency")
        dependent = replace(self.proof(2), hashes={dependency: hashlib.sha256(b"old").hexdigest()})
        real_push = self.repo.push
        pushes = []

        def race(candidate):
            if not pushes:
                dep.write_bytes(b"new")
                self.git("add", "lean")
                self.git("commit", "-qm", "Concurrent update")
                dep.write_bytes(b"old")  # Jenkins still has its original trusted snapshot
            pushes.append(candidate)
            real_push(candidate)

        with patch.object(self.repo, "push", side_effect=race):
            results = private_batch(self.repo, self.app, [(1, proof), (2, dependent)], self.base, False)
        self.assertEqual(len(pushes), 2)
        self.assertNotEqual(*pushes)
        self.assertEqual(self.git("rev-parse", "main").decode().strip(), results[1][0])
        self.assertEqual(self.git("show", "main:lean/Conjectures/Dependency.lean"), b"new")
        self.assertIsInstance(results[2], ValueError)
        self.assertFalse(self.git("ls-tree", "main", "--", dependent.path))

    def test_dry_run_leaves_remote_at_original_commit(self):
        with patch.object(self.repo, "push") as push:
            result = private_batch(self.repo, self.app, [(1, self.proof(1))], self.base, True)
        push.assert_not_called()
        self.assertIsNone(result[1][0])
        self.assertEqual(self.git("rev-parse", "main").decode().strip(), self.start)

    def test_publication_requires_the_exact_judge_policy_on_main(self):
        path = "deploy/jenkins/leck/Policy.lean"
        policy = self.base / path
        policy.parent.mkdir(parents=True)
        policy.write_bytes(b"reviewed policy")
        self.git("add", path)
        self.git("commit", "-qm", "Admit source judge")
        self.app.request.side_effect = lambda *_: {"object": {"sha": self.git("rev-parse", "main").decode().strip()}}
        files = {path: hashlib.sha256(policy.read_bytes()).hexdigest()}
        proof = replace(self.proof(1), judge_files=files)
        accepted = private_batch(self.repo, self.app, [(1, proof)], self.base, False)
        self.assertNotIsInstance(accepted[1], Exception)
        self.assertEqual(accepted[1][0], self.git("rev-parse", "main").decode().strip())

        policy.write_bytes(b"new policy")
        self.git("add", path)
        self.git("commit", "-qm", "Change policy")
        policy.write_bytes(b"reviewed policy")  # Immutable CI snapshot still has the admitted bytes.
        next_proof = replace(self.proof(2), judge_files=files)
        with patch.object(self.repo, "push", wraps=self.repo.push) as push:
            blocked = private_batch(self.repo, self.app, [(2, next_proof)], self.base, False)
        self.assertIsInstance(blocked[2], ValueError)
        self.assertIn(path, str(blocked[2]))
        push.assert_not_called()

    def test_executable_judge_input_keeps_its_snapshot_mode(self):
        path = "deploy/jenkins/leck/worker"
        worker = self.base / path
        worker.parent.mkdir(parents=True)
        worker.write_bytes(b"reviewed launcher")
        worker.chmod(0o755)
        self.git("add", "--chmod=+x", path)
        self.git("commit", "-qm", "Admit executable worker")
        files = {path: hashlib.sha256(worker.read_bytes()).hexdigest()}
        self.app.request.side_effect = lambda *_: {"object": {"sha": self.git("rev-parse", "main").decode().strip()}}
        published = private_batch(self.repo, self.app, [(1, replace(self.proof(1), judge_files=files))], self.base, False)
        self.assertNotIsInstance(published[1], Exception)
        self.assertEqual(published[1][0], self.git("rev-parse", "main").decode().strip())

        self.git("update-index", "--chmod=-x", path)
        self.git("commit", "-qm", "Remove executable bit on main")
        with patch.object(self.repo, "push", wraps=self.repo.push) as push:
            held = private_batch(self.repo, self.app, [(2, replace(self.proof(2), judge_files=files))], self.base, False)
        self.assertIsInstance(held[2], ValueError)
        self.assertIn(path, str(held[2]))
        push.assert_not_called()

    def test_folder_publication_is_atomic_and_replays_after_cleanup(self):
        store = self.base.parent
        current = store / "current"
        current.symlink_to(self.base)
        head = "1" * 40
        entry = "lean/Conjectures/Test/Entry.lean"
        helper = "lean/Conjectures/Test/Entry/Helper.lean"
        sources = {entry: b"import Conjectures.Test.Entry.Helper", helper: b"theorem helper : True := trivial"}
        files = [{"path": p, "bytes": len(s), "sha256": hashlib.sha256(s).hexdigest()} for p, s in sources.items()]
        rests = [{"module": m, "sha256": f["sha256"]} for m, f in zip(
            ["Conjectures.Test.Entry", "Conjectures.Test.Entry.Helper"], files)]
        gap = {"id": "L-test", "file": entry, "module": rests[0]["module"]}
        (self.base / "research").mkdir()
        (self.base / "research/gaps.json").write_text(json.dumps({"gaps": [gap]}))
        (self.base / "research/problems.json").write_text("{}")
        record = {"lemma_id": gap["id"], "module": gap["module"], "kind": "prove", "head_sha": head,
                  "verdict": "ACCEPTED", "run_id": 1, "run_attempt": 1,
                  "manifest": {"files": files, "rests_on": rests, "defs": []}}
        submissions = store / "submissions"
        folder = submissions / head
        for path, content in sources.items():
            (folder / path).parent.mkdir(parents=True, exist_ok=True)
            (folder / path).write_bytes(content)
        (folder / "manifest.json").write_text(json.dumps(files, sort_keys=True, separators=(",", ":")))
        (folder / "ticket.json").write_text('{"v":2,"handle":"alice"}')
        conflict = self.base / helper
        conflict.parent.mkdir(parents=True)
        conflict.write_bytes(b"conflict")
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        self.app.permissions = {}
        self.app.request.return_value = {"object": {"sha": self.start}}
        with patch.object(ProofGit, "url", self.remote.as_uri()), patch(
            "merge_proofs.eligible", return_value=[(1, 0, head, json.dumps(record), 0)]
        ):
            drain(db, self.app, store, 1, submissions_dir=submissions)
            self.assertEqual(self.git("rev-parse", "main").decode().strip(), self.start)
            self.assertEqual(current.resolve(), self.base)
            self.assertFalse((current / entry).exists())
            self.assertFalse((current / "verified-imports.json").exists())

            conflict.unlink()
            drain(db, self.app, store, 1, submissions_dir=submissions)
            revision = self.git("rev-parse", "main").decode().strip()
            active = current.resolve()
            self.assertFalse(folder.exists())
            self.assertEqual(self.git("rev-parse", "main^").decode().strip(), self.start)
            self.assertEqual(json.loads((active / "verified-imports.json").read_bytes()),
                             {r["module"]: r["sha256"] for r in rests})
            changes = []
            for path, content in sources.items():
                self.assertEqual(self.git("show", "main:" + path), content)
                self.assertEqual((active / path).read_bytes(), content)
                changes.append({"filename": path, "status": "added",
                                "sha": self.git("rev-parse", "main:" + path).decode().strip()})
            self.app.request.side_effect = [[{"sha": revision}], {"sha": revision, "files": changes},
                                            {"object": {"sha": revision}}]
            drain(db, self.app, store, 1, submissions_dir=submissions)
            self.assertEqual(db.execute("SELECT state,revision FROM proof_merges").fetchone(), ("merged", revision))
            self.assertEqual(current.resolve(), active)
            self.assertEqual(self.git("rev-parse", "main").decode().strip(), revision)
