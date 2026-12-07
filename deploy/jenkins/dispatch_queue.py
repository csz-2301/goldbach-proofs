"""Queueing policy abstraction and user/problem round-robin scheduler for CI dispatch."""

from __future__ import annotations

import os
from abc import ABC, abstractmethod
from collections import OrderedDict, deque
from dataclasses import dataclass

DEFAULT_POLICY_NAME = "round_robin"


@dataclass(frozen=True)
class QueuedJob:
    """Normalized pending CI job ready to enter a lane's queueing policy."""

    job_id: int
    kind: str
    sha: str
    pr: int
    trigger: str
    name: str
    lane: str
    user: str
    problem: str
    dedup: bool = True
    handle: str = ""
    gap: str = ""
    task_kind: str = ""
    module: str = ""
    statement_sha256: str = ""


class DispatchQueuePolicy(ABC):
    """Strategy interface for ordering, deduplicating, and selecting pending CI jobs."""

    @abstractmethod
    def enqueue(self, job: QueuedJob) -> list[QueuedJob]:
        """Add a pending job and return any older pending jobs superseded by it."""

    @abstractmethod
    def peek_next(self) -> QueuedJob | None:
        """Inspect the next candidate job without modifying queue state."""

    @abstractmethod
    def pop_next(self) -> QueuedJob | None:
        """Pop the next job to dispatch and advance scheduling fairness state."""

    @abstractmethod
    def skip_next(self) -> QueuedJob | None:
        """Drop the current head job for this cycle without consuming a user's turn."""

    def mark_refused(self, job: QueuedJob) -> None:
        """Undo a popped job's round-robin turn after an explicit downstream refusal."""

    @abstractmethod
    def is_empty(self) -> bool:
        """Return True when no pending jobs remain in the queue."""

    @abstractmethod
    def __len__(self) -> int:
        """Return the number of pending jobs currently held by the queue."""

    def snapshot_state(self) -> object:
        """Return JSON-serializable state to persist across oneshot dispatch cycles."""
        return None

    def restore_state(self, state: object) -> None:
        """Restore persisted state from an earlier dispatch cycle before enqueuing jobs."""


class FifoQueuePolicy(DispatchQueuePolicy):
    """Legacy FIFO queueing policy without per-user fairness or deduplication."""

    def __init__(self) -> None:
        self._items: deque[QueuedJob] = deque()

    def enqueue(self, job: QueuedJob) -> list[QueuedJob]:
        self._items.append(job)
        return []

    def peek_next(self) -> QueuedJob | None:
        return self._items[0] if self._items else None

    def pop_next(self) -> QueuedJob | None:
        return self._items.popleft() if self._items else None

    def skip_next(self) -> QueuedJob | None:
        return self._items.popleft() if self._items else None

    def is_empty(self) -> bool:
        return not self._items

    def __len__(self) -> int:
        return len(self._items)


class UserProblemRoundRobinPolicy(DispatchQueuePolicy):
    """Two-level ordered-map round-robin queue: user -> (problem -> QueuedJob).

    - Outer OrderedDict: one entry per active user in round-robin turn order.
    - Inner OrderedDict: one entry per pending problem for that user in arrival order.
    - Re-submitting the same (user, problem) when ``dedup=True`` overwrites the older
      pending job in place and reports the older job as superseded.
    - ``pop_next()`` pops the oldest pending problem from the front user, deletes the
      user entry as soon as their inner map becomes empty, or rotates the user to the
      back of the outer map for round-robin fairness.
    - Persists both outer user order and per-user inner problem order across oneshot
      dispatch cycles so in-place replacements keep their original problem slot.
    """

    def __init__(self) -> None:
        self._users: OrderedDict[str, OrderedDict[str, QueuedJob]] = OrderedDict()
        self._restored_user_order: list[str] = []
        self._restored_problem_orders: dict[str, list[str]] = {}
        self._order_pending = False
        self._deferred_problems: OrderedDict[str, list[str]] = OrderedDict()
        self._pending_retry_users: OrderedDict[str, None] = OrderedDict()
        self._count = 0

    def _apply_restored_order(self) -> None:
        if not self._order_pending:
            return
        self._order_pending = False
        if not self._users:
            self._restored_user_order = []
            self._restored_problem_orders = {}
            return
        if self._restored_user_order:
            reordered_users: OrderedDict[str, OrderedDict[str, QueuedJob]] = OrderedDict()
            for user_key in self._restored_user_order:
                problems = self._users.pop(user_key, None)
                if problems:
                    reordered_users[user_key] = problems
            for user_key, problems in self._users.items():
                reordered_users[user_key] = problems
            self._users = reordered_users
        if self._restored_problem_orders:
            for user_key, problem_order in self._restored_problem_orders.items():
                problems = self._users.get(user_key)
                if not problems or not problem_order:
                    continue
                reordered_problems: OrderedDict[str, QueuedJob] = OrderedDict()
                for problem_key in problem_order:
                    job = problems.pop(problem_key, None)
                    if job is not None:
                        reordered_problems[problem_key] = job
                for problem_key, job in problems.items():
                    reordered_problems[problem_key] = job
                self._users[user_key] = reordered_problems
        self._restored_user_order = []
        self._restored_problem_orders = {}

    def restore_state(self, state: object) -> None:
        raw_user_order = None
        raw_problem_orders = None
        if isinstance(state, dict):
            raw_user_order = state.get("user_order")
            raw_problem_orders = state.get("problem_orders")
        elif isinstance(state, list):
            raw_user_order = state

        user_order: list[str] = []
        if isinstance(raw_user_order, list):
            seen: set[str] = set()
            for item in raw_user_order:
                if isinstance(item, str) and item not in seen:
                    seen.add(item)
                    user_order.append(item)

        problem_orders: dict[str, list[str]] = {}
        if isinstance(raw_problem_orders, dict):
            for user_key, raw_problems in raw_problem_orders.items():
                if not isinstance(user_key, str) or not isinstance(raw_problems, list):
                    continue
                seen_p: set[str] = set()
                ordered_p: list[str] = []
                for p in raw_problems:
                    if isinstance(p, str) and p not in seen_p:
                        seen_p.add(p)
                        ordered_p.append(p)
                if ordered_p:
                    problem_orders[user_key] = ordered_p

        self._restored_user_order = user_order
        self._restored_problem_orders = problem_orders
        self._order_pending = bool(user_order or problem_orders)

    def snapshot_state(self) -> dict[str, object]:
        self._apply_restored_order()
        user_order: list[str] = []
        seen_users: set[str] = set()
        # Users whose latest turn was explicitly refused keep priority ahead of rotated users.
        for user_key in self._pending_retry_users:
            if user_key not in seen_users:
                seen_users.add(user_key)
                user_order.append(user_key)
        for user_key in self._users:
            if user_key not in seen_users:
                seen_users.add(user_key)
                user_order.append(user_key)
        for user_key in self._deferred_problems:
            if user_key not in seen_users:
                seen_users.add(user_key)
                user_order.append(user_key)

        problem_orders: dict[str, list[str]] = {}
        for user_key in user_order:
            ordered_p: list[str] = []
            seen_p: set[str] = set()
            for problem_key in self._deferred_problems.get(user_key, ()):
                if problem_key not in seen_p:
                    seen_p.add(problem_key)
                    ordered_p.append(problem_key)
            for problem_key in self._users.get(user_key, ()):
                if problem_key not in seen_p:
                    seen_p.add(problem_key)
                    ordered_p.append(problem_key)
            if ordered_p:
                problem_orders[user_key] = ordered_p

        return {
            "user_order": user_order,
            "problem_orders": problem_orders,
        }

    def enqueue(self, job: QueuedJob) -> list[QueuedJob]:
        problems = self._users.get(job.user)
        if problems is None:
            problems = OrderedDict()
            self._users[job.user] = problems
        problem_key = job.problem if job.dedup else f"{job.problem}#job:{job.job_id}"
        existing = problems.get(problem_key)
        if existing is not None:
            if job.job_id > existing.job_id:
                problems[problem_key] = job
                return [existing]
            if job.job_id < existing.job_id:
                return [job]
            return []
        problems[problem_key] = job
        self._count += 1
        return []

    def peek_next(self) -> QueuedJob | None:
        self._apply_restored_order()
        if not self._users:
            return None
        problems = next(iter(self._users.values()))
        return next(iter(problems.values()))

    def pop_next(self) -> QueuedJob | None:
        self._apply_restored_order()
        if not self._users:
            return None
        user_key, problems = next(iter(self._users.items()))
        _, job = problems.popitem(last=False)
        self._count -= 1
        self._pending_retry_users.pop(user_key, None)
        if not problems:
            del self._users[user_key]
        else:
            self._users.move_to_end(user_key, last=True)
        return job

    def mark_refused(self, job: QueuedJob) -> None:
        problem_key = job.problem if job.dedup else f"{job.problem}#job:{job.job_id}"
        self._pending_retry_users[job.user] = None
        deferred = self._deferred_problems.setdefault(job.user, [])
        if problem_key not in deferred:
            deferred.append(problem_key)

    def skip_next(self) -> QueuedJob | None:
        self._apply_restored_order()
        if not self._users:
            return None
        user_key, problems = next(iter(self._users.items()))
        _, job = problems.popitem(last=False)
        self._count -= 1
        if not problems:
            del self._users[user_key]
        return job

    def is_empty(self) -> bool:
        return self._count == 0

    def __len__(self) -> int:
        return self._count

    def promote_problem(self, user_key: str, problem_key: str, before_problems: set[str]) -> None:
        """Move a cross-lane promoted problem ahead of problems that arrived later."""
        self._apply_restored_order()
        problems = self._users.get(user_key)
        if not problems or problem_key not in problems or not before_problems:
            return
        reordered: OrderedDict[str, QueuedJob] = OrderedDict()
        inserted = False
        target_job = problems[problem_key]
        for key, job in problems.items():
            if key == problem_key:
                continue
            if not inserted and key in before_problems:
                reordered[problem_key] = target_job
                inserted = True
            reordered[key] = job
        if not inserted:
            reordered[problem_key] = target_job
        self._users[user_key] = reordered


_POLICIES: dict[str, type[DispatchQueuePolicy]] = {
    "round_robin": UserProblemRoundRobinPolicy,
    "fifo": FifoQueuePolicy,
}


def configured_policy_name() -> str:
    """Read the configured queueing policy name from the environment."""
    raw = os.environ.get("GOLDBACH_DISPATCH_QUEUE_POLICY", DEFAULT_POLICY_NAME).strip().lower()
    return raw or DEFAULT_POLICY_NAME


def build_policy(name: str | None = None) -> DispatchQueuePolicy:
    """Instantiate a queueing policy by name (defaulting to the configured policy)."""
    key = configured_policy_name() if name is None else name.strip().lower()
    policy_cls = _POLICIES.get(key)
    if policy_cls is None:
        valid = ", ".join(sorted(_POLICIES))
        raise ValueError(f"Unknown dispatch queue policy {key!r}; expected one of: {valid}")
    return policy_cls()
