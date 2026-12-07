import sys
import unittest
from pathlib import Path

RESEARCH_DIR = str(Path(__file__).resolve().parents[2] / "research")
if RESEARCH_DIR not in sys.path:
    sys.path.insert(0, RESEARCH_DIR)

from register_proof_imports import BRANCH, merge_pending_import_pull


class FakeApp:
    def __init__(self, responses):
        self.responses = responses
        self.calls = []

    def request(self, method, path, payload=None):
        self.calls.append((method, path, payload))
        key = (method, path)
        if key in self.responses:
            return self.responses[key]
        if method == "PATCH":
            return {"state": "closed"}
        if method == "PUT":
            return {"merged": True}
        raise KeyError(key)


class RegisterProofImportsTests(unittest.TestCase):
    REPO = "repos/o/r"
    HEAD = "a" * 40

    def _pull(self, branch_sha):
        return {
            "number": 8172,
            "head": {"sha": self.HEAD, "ref": f"{BRANCH}-{branch_sha[:12]}"},
        }

    def test_closes_failed_import_pr_once_main_has_moved(self):
        old_main = "1" * 40
        new_main = "2" * 40
        app = FakeApp({
            ("GET", f"{self.REPO}/commits/{self.HEAD}/check-runs?check_name=Goldbach+CI+%2F+catalogue+PR&per_page=20"): {
                "check_runs": [{
                    "head_sha": self.HEAD,
                    "name": "Goldbach CI / catalogue PR",
                    "status": "completed",
                    "conclusion": "failure",
                }]
            },
            ("GET", f"{self.REPO}/git/ref/heads/main"): {"object": {"sha": new_main}},
        })
        self.assertFalse(merge_pending_import_pull(app, self.REPO, self._pull(old_main)))
        self.assertIn(("PATCH", f"{self.REPO}/pulls/8172", {"state": "closed"}), app.calls)

    def test_keeps_failed_import_pr_open_when_main_has_not_moved(self):
        same_main = "1" * 40
        app = FakeApp({
            ("GET", f"{self.REPO}/commits/{self.HEAD}/check-runs?check_name=Goldbach+CI+%2F+catalogue+PR&per_page=20"): {
                "check_runs": [{
                    "head_sha": self.HEAD,
                    "name": "Goldbach CI / catalogue PR",
                    "status": "completed",
                    "conclusion": "failure",
                }]
            },
            ("GET", f"{self.REPO}/git/ref/heads/main"): {"object": {"sha": same_main}},
        })
        self.assertFalse(merge_pending_import_pull(app, self.REPO, self._pull(same_main)))
        self.assertFalse(any(m == "PATCH" for m, _, _ in app.calls))

    def test_waits_when_retry_check_is_in_progress(self):
        old_main = "1" * 40
        app = FakeApp({
            ("GET", f"{self.REPO}/commits/{self.HEAD}/check-runs?check_name=Goldbach+CI+%2F+catalogue+PR&per_page=20"): {
                "check_runs": [
                    {
                        "head_sha": self.HEAD,
                        "name": "Goldbach CI / catalogue PR",
                        "status": "completed",
                        "conclusion": "failure",
                    },
                    {
                        "head_sha": self.HEAD,
                        "name": "Goldbach CI / catalogue PR",
                        "status": "in_progress",
                        "conclusion": None,
                    },
                ]
            },
        })
        self.assertFalse(merge_pending_import_pull(app, self.REPO, self._pull(old_main)))
        self.assertFalse(any(m == "PATCH" for m, _, _ in app.calls))

    def test_merges_when_catalogue_check_succeeds(self):
        old_main = "1" * 40
        app = FakeApp({
            ("GET", f"{self.REPO}/commits/{self.HEAD}/check-runs?check_name=Goldbach+CI+%2F+catalogue+PR&per_page=20"): {
                "check_runs": [{
                    "head_sha": self.HEAD,
                    "name": "Goldbach CI / catalogue PR",
                    "status": "completed",
                    "conclusion": "success",
                }]
            },
            ("GET", f"{self.REPO}/pulls/8172"): {"mergeable": True},
        })
        self.assertTrue(merge_pending_import_pull(app, self.REPO, self._pull(old_main)))
        self.assertIn(("PUT", f"{self.REPO}/pulls/8172/merge", {"merge_method": "squash"}), app.calls)


if __name__ == "__main__":
    unittest.main()
