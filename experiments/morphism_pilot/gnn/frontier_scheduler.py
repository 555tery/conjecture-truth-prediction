import heapq
import math
import time
from collections import Counter, deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass, field
from typing import Any, Callable, Iterable

try:
    import resource
except ImportError:
    resource = None


@dataclass(frozen=True)
class SearchState:
    key: str
    payload: Any
    symbolic: float = 0.


@dataclass(frozen=True)
class CheckResult:
    status: str
    children: tuple[SearchState, ...] = ()
    certificate: Any = None
    proof_checks: int = 0


@dataclass
class Entry:
    state: SearchState
    sequence: int


@dataclass
class Report:
    strategy: str
    verifier_workers: int
    scorer_workers: int
    fairness_every: int
    enqueued: int = 0
    duplicates: int = 0
    states_started: int = 0
    states_completed: int = 0
    proof_checks: int = 0
    status_counts: dict = field(default_factory=dict)
    certified: int = 0
    scorer_batches: int = 0
    scorer_candidates: int = 0
    scorer_applied: int = 0
    scorer_stale: int = 0
    scorer_errors: int = 0
    scorer_reported_model_scored: int = 0
    scorer_reported_cache_hits: int = 0
    symbolic_dispatches: int = 0
    learned_dispatches: int = 0
    fifo_dispatches: int = 0
    pending_at_stop: int = 0
    complete: bool = False
    stop_reason: str = ""
    first_certificate_ms: float | None = None
    wall_ms: float = 0.
    process_cpu_ms: float = 0.
    child_cpu_ms: float | None = None
    verifier_thread_cpu_ms: float = 0.
    scorer_thread_cpu_ms: float = 0.
    verifier_task_wall_ms: float = 0.
    scorer_task_wall_ms: float = 0.
    ranker_setup_wall_ms: float = 0.
    ranker_setup_cpu_ms: float = 0.
    trace: list = field(default_factory=list)


@dataclass
class SearchResult:
    report: Report
    certificates: list
    visited: set
    completed: set


def children_cpu_ms():
    if resource is None:
        return None
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return 1000 * (r.ru_utime + r.ru_stime)


def time_call(fn, *args):
    wall = time.perf_counter()
    cpu = time.thread_time()
    try:
        value = fn(*args)
        error = None
    except Exception as exc:
        value = None
        error = exc
    finished = time.perf_counter()
    return value, error, 1000 * (finished - wall), 1000 * (time.thread_time() - cpu), finished


class FrontierScheduler:
    def __init__(
        self, verify: Callable[[SearchState], CheckResult], *,
        build_graph: Callable[[Any], Any] | None = None,
        score_graphs: Callable[[list], tuple[list[float], dict]] | None = None,
        total_workers=2, verifier_workers=None, score_batch_size=32,
        fairness_every=8, trace=False
    ):
        if (build_graph is None) != (score_graphs is None):
            raise ValueError("graph builder and scorer must be supplied together")
        self.scorer_workers = int(score_graphs is not None)
        self.verifier_workers = total_workers - self.scorer_workers if verifier_workers is None else verifier_workers
        if self.verifier_workers < 1 or self.verifier_workers + self.scorer_workers != total_workers:
            raise ValueError("matched worker budget: verifier + scorer must equal total_workers")
        if score_batch_size < 2 or fairness_every < 1:
            raise ValueError("invalid batching or fairness bounds")
        self.verify = verify
        self.build_graph = build_graph
        self.score_graphs = score_graphs
        self.score_batch_size = score_batch_size
        self.fairness_every = fairness_every
        self.trace_enabled = trace

    def _score(self, states):
        graphs = [self.build_graph(state.payload) for state in states]
        result = self.score_graphs(graphs)
        if not isinstance(result, tuple) or len(result) != 2:
            raise ValueError("scorer must return (scores, telemetry)")
        scores, telemetry = result
        scores = list(scores)
        if len(scores) != len(states) or any(not math.isfinite(float(s)) for s in scores):
            raise ValueError("invalid scalar score vector")
        return [float(s) for s in scores], telemetry if isinstance(telemetry, dict) else {}

    def run(self, initial: Iterable[SearchState], *, stop_on_first=False,
            max_states=None, max_wall_seconds=None):
        if max_states is not None and max_states < 0:
            raise ValueError("negative max_states")
        if max_wall_seconds is not None and max_wall_seconds < 0:
            raise ValueError("negative wall budget")
        start = time.perf_counter()
        proc_start = time.process_time()
        child_start = children_cpu_ms()
        report = Report("asynchronous-learned" if self.scorer_workers else "symbolic",
                        self.verifier_workers, self.scorer_workers, self.fairness_every)
        pending = {}
        visited = set()
        completed = set()
        certificates = []
        statuses = Counter()
        symbolic_heap = []
        unscored_heap = []
        learned_heap = []
        fifo = deque()
        verify_futures = {}
        score_future = None
        score_entries = []
        stopping = None

        def add(state):
            if not isinstance(state, SearchState) or not isinstance(state.key, str) or not state.key:
                raise ValueError("states require a nonempty canonical string key")
            priority = float(state.symbolic)
            if not math.isfinite(priority):
                raise ValueError("nonfinite symbolic priority")
            if state.key in visited:
                report.duplicates += 1
                return
            visited.add(state.key)
            seq = report.enqueued
            report.enqueued += 1
            pending[state.key] = Entry(state, seq)
            p = (-priority, seq, state.key)
            heapq.heappush(symbolic_heap, p)
            heapq.heappush(unscored_heap, p)
            fifo.append(state.key)

        def pop(heap):
            while heap:
                key = heapq.heappop(heap)[-1]
                if key in pending:
                    return key
            return None

        def choose():
            if (report.states_started + 1) % self.fairness_every == 0:
                while fifo:
                    key = fifo.popleft()
                    if key in pending:
                        return key, "fifo"
            key = pop(learned_heap)
            if key is not None:
                return key, "learned"
            key = pop(symbolic_heap)
            if key is None:
                raise RuntimeError("pending state has no symbolic queue entry")
            return key, "symbolic"

        def limits():
            if max_states is not None and report.states_started >= max_states:
                return "state-budget"
            if max_wall_seconds is not None and time.perf_counter() - start >= max_wall_seconds:
                return "wall-budget"
            return None

        def process_score():
            nonlocal score_future, score_entries
            result, error, wall, cpu, _ = score_future.result()
            report.scorer_task_wall_ms += wall
            report.scorer_thread_cpu_ms += cpu
            if error is not None:
                report.scorer_errors += 1
            else:
                scores, telemetry = result
                for field_name, key in (("scorer_reported_model_scored", "model_scored"),
                                        ("scorer_reported_cache_hits", "cache_hits")):
                    v = telemetry.get(key)
                    if type(v) is int and v >= 0:
                        setattr(report, field_name, getattr(report, field_name) + v)
                for entry, score in zip(score_entries, scores):
                    key = entry.state.key
                    if key not in pending:
                        report.scorer_stale += 1
                        continue
                    heapq.heappush(learned_heap, (-score, -float(entry.state.symbolic), entry.sequence, key))
                    report.scorer_applied += 1
            score_future = None
            score_entries = []

        def process_check(future):
            nonlocal stopping
            entry, _ = verify_futures.pop(future)
            result, error, wall, cpu, finished = future.result()
            report.verifier_task_wall_ms += wall
            report.verifier_thread_cpu_ms += cpu
            if error is not None:
                raise RuntimeError(f"verifier callback failed for {entry.state.key}") from error
            if not isinstance(result, CheckResult) or result.status not in {"expanded", "rejected", "unknown", "certified"}:
                raise ValueError("verifier must return a valid CheckResult")
            if type(result.proof_checks) is not int or result.proof_checks < 0:
                raise ValueError("invalid verifier proof-check accounting")
            if result.status == "certified" and result.certificate is None:
                raise ValueError("certified result requires a verifier-provided certificate")
            report.states_completed += 1
            report.proof_checks += result.proof_checks
            statuses[result.status] += 1
            completed.add(entry.state.key)
            if result.status == "certified":
                certificates.append((entry.state.key, result.certificate))
                certificate_ms = (finished - start) * 1000
                if report.first_certificate_ms is None or certificate_ms < report.first_certificate_ms:
                    report.first_certificate_ms = certificate_ms
                if stop_on_first:
                    stopping = stopping or "first-certificate"
            for child in result.children:
                add(child)

        for state in initial:
            add(state)

        verify_pool = ThreadPoolExecutor(max_workers=self.verifier_workers, thread_name_prefix="verify")
        score_pool = ThreadPoolExecutor(max_workers=1, thread_name_prefix="score") if self.scorer_workers else None
        try:
            while True:
                if score_future is not None and score_future.done():
                    process_score()
                ready = sorted((f for f in verify_futures if f.done()), key=lambda f: verify_futures[f][1])
                for future in ready:
                    process_check(future)
                stopping = stopping or limits()

                while not stopping and pending and len(verify_futures) < self.verifier_workers:
                    key, mode = choose()
                    entry = pending.pop(key)
                    report.states_started += 1
                    if mode == "fifo":
                        report.fifo_dispatches += 1
                    elif mode == "learned":
                        report.learned_dispatches += 1
                    else:
                        report.symbolic_dispatches += 1
                    if self.trace_enabled:
                        report.trace.append((entry.state.key, mode))
                    f = verify_pool.submit(time_call, self.verify, entry.state)
                    verify_futures[f] = (entry, report.states_started)
                    stopping = limits()

                if not stopping and score_pool is not None and score_future is None and len(pending) >= 2:
                    score_entries = []
                    while unscored_heap and len(score_entries) < self.score_batch_size:
                        key = pop(unscored_heap)
                        if key is None:
                            break
                        score_entries.append(pending[key])
                    if score_entries:
                        report.scorer_batches += 1
                        report.scorer_candidates += len(score_entries)
                        score_future = score_pool.submit(time_call, self._score, [e.state for e in score_entries])

                if not verify_futures and (stopping or not pending):
                    if score_future is not None:
                        process_score()
                    break
                active = list(verify_futures)
                if score_future is not None:
                    active.append(score_future)
                if not active:
                    raise RuntimeError("scheduler has pending work but no runnable task")
                timeout = None
                if max_wall_seconds is not None and not stopping:
                    timeout = max(0., max_wall_seconds - (time.perf_counter() - start))
                wait(active, timeout=timeout, return_when=FIRST_COMPLETED)
        finally:
            verify_pool.shutdown(wait=True, cancel_futures=True)
            if score_pool is not None:
                score_pool.shutdown(wait=True, cancel_futures=True)

        report.status_counts = dict(statuses)
        report.certified = len(certificates)
        report.pending_at_stop = len(pending)
        report.complete = not pending and report.states_completed == report.enqueued and statuses["unknown"] == 0
        report.stop_reason = stopping or ("exhausted" if report.complete else "unknown-results")
        report.wall_ms = (time.perf_counter() - start) * 1000
        report.process_cpu_ms = (time.process_time() - proc_start) * 1000
        child_end = children_cpu_ms()
        report.child_cpu_ms = child_end - child_start if child_end is not None and child_start is not None else None
        return SearchResult(report, certificates, visited, completed)


def compare_matched(initial_factory, verifier_factory, build_graph, ranker_factory, *,
                    total_workers=2, score_batch_size=32, fairness_every=8,
                    stop_on_first=False, max_states=None, max_wall_seconds=None, trace=False,
                    guided_first=False):
    if total_workers < 2:
        raise ValueError("matched comparison requires at least two workers")
    def run_plain():
        baseline = FrontierScheduler(verifier_factory(), total_workers=total_workers,
                                     fairness_every=fairness_every, trace=trace)
        return baseline.run(initial_factory(), stop_on_first=stop_on_first,
                            max_states=max_states, max_wall_seconds=max_wall_seconds)
    def run_guided():
        ranker_setup_start = time.perf_counter()
        ranker_cpu_start = time.process_time()
        ranker = ranker_factory()
        ranker_setup_wall = (time.perf_counter() - ranker_setup_start) * 1000
        ranker_setup_cpu = (time.process_time() - ranker_cpu_start) * 1000
        learned = FrontierScheduler(verifier_factory(), build_graph=build_graph,
                                    score_graphs=ranker.score_frontier, total_workers=total_workers,
                                    score_batch_size=score_batch_size, fairness_every=fairness_every, trace=trace)
        guided = learned.run(initial_factory(), stop_on_first=stop_on_first,
                             max_states=max_states, max_wall_seconds=max_wall_seconds)
        guided.report.ranker_setup_wall_ms = ranker_setup_wall
        guided.report.ranker_setup_cpu_ms = ranker_setup_cpu
        return guided
    if guided_first:
        guided, plain = run_guided(), run_plain()
    else:
        plain, guided = run_plain(), run_guided()
    return plain, guided
