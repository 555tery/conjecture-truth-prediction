import argparse
import hashlib
import json
import math
import os
import random
import re
import signal
import statistics
import subprocess
import tempfile
import threading
import time
from collections import defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path

from frontier_scheduler import CheckResult, FrontierScheduler, SearchState

TRUSTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SAFE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\Z")
AXIOM_LINE = re.compile(r"['`]?([A-Za-z_][A-Za-z0-9_'.]*?)['`]? (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
MODES = ("symbolic-two", "learned-sequential", "learned-async")


@dataclass(frozen=True)
class Candidate:
    id: str
    goal: str
    claim: str
    file: Path
    symbolic: float
    graph: object
    audit_hash: str


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def audit_rows(output, required):
    rows = {}
    for match in AXIOM_LINE.finditer(output):
        name, raw = match.groups()
        values = {a.strip().strip("'\x60") for a in raw.split(",") if a.strip()} if raw else set()
        if name in rows and set(rows[name]) != values:
            raise ValueError(f"inconsistent axiom audit for {name}")
        rows[name] = sorted(values)
    unexpected = sorted(set(a for row in rows.values() for a in row) - TRUSTED_AXIOMS)
    return {"complete": all(n in rows for n in required), "forbidden": unexpected, "rows": rows}


def safe_name(s):
    if not isinstance(s, str) or not SAFE_NAME.fullmatch(s):
        raise ValueError("invalid Lean audit declaration name")
    return s


def append_independent_checks(source, checks):
    if not isinstance(checks, list) or not checks:
        raise ValueError("each candidate requires independent expected theorem checks")
    additions, required = [], []
    for c in checks:
        declaration = safe_name(c["declaration"])
        if declaration in required:
            raise ValueError("duplicate audit declaration")
        required.append(declaration)
        ty = c["expected_type"]
        if not isinstance(ty, str) or not ty.strip() or "\n" in ty or "\r" in ty:
            raise ValueError("expected_type must be a nonempty independent Lean type expression, on one line")
        additions.extend((f"example : {ty} := @{declaration}", f"#print axioms {declaration}"))
        refs = c.get("required_direct_refs", [])
        if not isinstance(refs, list):
            raise ValueError("required_direct_refs must be a list")
        if refs:
            additions.extend(("open Lean in", "run_cmd do",
                f"  let some info := (← getEnv).find? `{declaration} | throwError \"missing checked declaration\"",
                "  let some proof := info.value? true | throwError \"missing checked value\""))
            for ref in refs:
                name = safe_name(ref)
                additions.extend((f"  unless proof.getUsedConstantsAsSet.contains `{name} do",
                                  "    throwError \"required direct proof dependency absent\""))
    return source + "\n\n" + "\n".join(additions) + "\n", required


def prepare_candidates(manifest_path, graphs, staging, candidate_root):
    manifest = read_json(manifest_path)
    rows = manifest["candidates"]
    provenance = manifest.get("symbolic_priority_provenance")
    if not isinstance(provenance, str) or not provenance.strip():
        raise ValueError("state how symbolic priorities were assigned before verification")
    if not isinstance(rows, list) or not rows:
        raise ValueError("nonempty trusted candidate manifest required")
    by_graph = {g.id: g for g in graphs}
    seen = set()
    seen_audited = set()
    prepared = []
    required_checks = {}
    for r in rows:
        if set(r) & {"label", "exists", "success", "status", "verified", "evidence"}:
            raise ValueError("candidate manifest must not encode post-verification labels or outcomes")
        key = str(r["id"])
        if key in seen or key not in by_graph:
            raise ValueError("duplicate or unknown graph/candidate id: " + key)
        seen.add(key)
        source_file = (Path(manifest_path).parent / r["lean_file"]).resolve()
        if not source_file.is_relative_to(candidate_root) or source_file.suffix != ".lean" or not source_file.is_file():
            raise ValueError("candidate file must be a trusted .lean file inside candidate_root")
        source, required = append_independent_checks(source_file.read_text(encoding="utf-8"), r["checks"])
        digest = hashlib.sha256(source.encode()).hexdigest()
        if digest in seen_audited:
            raise ValueError("duplicate audited Lean candidate source; deduplicate before benchmark")
        seen_audited.add(digest)
        path = staging / ("Candidate_" + digest + ".lean")
        path.write_text(source, encoding="utf-8")
        priority = float(r.get("symbolic_priority", 0.))
        if not math.isfinite(priority):
            raise ValueError("symbolic priority must be finite")
        goal = str(r["goal_id"])
        claim = str(r.get("claim_id", goal))
        if not goal or not claim:
            raise ValueError("goal_id and claim_id must not be empty")
        g = by_graph[key]
        if g.label is not None:
            raise ValueError("benchmark graph states must not have labels")
        prepared.append(Candidate(key, goal, claim, path, priority, g, digest))
        required_checks[key] = required
    if seen != set(by_graph):
        raise ValueError("graph/candidate manifest sets differ; freeze selection before scoring")
    return prepared, required_checks, provenance


class LeanVerifier:
    def __init__(self, project, required_checks, timeout, lean_threads):
        self.project = project
        self.required_checks = required_checks
        self.timeout = timeout
        self.lean_threads = lean_threads
        self.logs = []
        self.lock = threading.Lock()

    def __call__(self, state):
        c = state.payload
        start = time.perf_counter()
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = str(self.lean_threads)
        env["OPENBLAS_NUM_THREADS"] = str(self.lean_threads)
        env["MKL_NUM_THREADS"] = str(self.lean_threads)
        args = ["lake", "env", "lean", f"--threads={self.lean_threads}", str(c.file)]
        child = subprocess.Popen(args, cwd=self.project, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True, errors="replace", start_new_session=True)
        timed_out = False
        try:
            stdout, stderr = child.communicate(timeout=self.timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            stdout, stderr = child.communicate()
        output = stdout + "\n" + stderr
        try:
            audit = audit_rows(output, self.required_checks[c.id])
        except ValueError as exc:
            audit = {"complete": False, "forbidden": [], "error": str(exc)}
        bad = re.search(r"\bsorryAx\b", output) is not None or "declaration uses 'sorry'" in output
        success = (child.returncode == 0 and not timed_out and audit["complete"]
                   and not audit["forbidden"] and not bad)
        reason = "certified" if success else "timeout" if timed_out else (
            "lean-exit" if child.returncode != 0 else "missing-audit" if not audit["complete"] else "untrusted-axiom")
        finished = time.perf_counter()
        elapsed = (finished - start) * 1000
        row = {"id": c.id, "goal": c.goal, "claim": c.claim, "status": "certified" if success else "unknown",
               "reason": reason, "returncode": child.returncode, "wall_ms": elapsed,
               "source_sha256": c.audit_hash, "audit": audit, "finished_monotonic": finished}
        if not success:
            row["diagnostic"] = output[-3000:]
        with self.lock:
            self.logs.append(row)
        if success:
            certificate = {"claim": c.claim, "source_sha256": c.audit_hash, "audit": audit}
            return CheckResult("certified", certificate=certificate, proof_checks=1)
        return CheckResult("unknown", proof_checks=1)


def family_audit(graphs, report_path, allow_development):
    report = read_json(report_path)
    splits = report["splits"]
    seen = set(splits["train"]["families"]) | set(splits["validation"]["families"])
    held = {g.family for g in graphs}
    if not all(held):
        raise ValueError("benchmark family metadata required for leakage checks")
    overlap = seen & held
    if overlap and not allow_development:
        raise ValueError(f"benchmark overlaps training/validation families: {sorted(overlap)}")
    return {"training_validation_families": sorted(seen), "benchmark_families": sorted(held),
            "overlap": sorted(overlap), "development_only": bool(overlap),
            "limitation": "declared family disjointness only; lineage/near-duplicate review must be independent"}


def setup_affinity(cpus):
    if not hasattr(os, "sched_getaffinity") or not hasattr(os, "sched_setaffinity"):
        raise RuntimeError("verified CPU affinity requires Linux")
    old = os.sched_getaffinity(0)
    if len(old) < cpus:
        raise RuntimeError("insufficient CPU cores in current allocation")
    selected = set(sorted(old)[:cpus])
    os.sched_setaffinity(0, selected)
    if os.sched_getaffinity(0) != selected:
        raise RuntimeError("failed to enforce CPU affinity")
    return old, sorted(selected)


def run_goal(mode, candidates, model, args, required_checks, ranker_class):
    goal_started = time.perf_counter()
    goal_cpu_started = time.process_time()
    verifier = LeanVerifier(args.project, required_checks, args.verify_timeout, args.lean_threads)
    graph = lambda c: c.graph
    states = [SearchState(c.id, c, c.symbolic) for c in candidates]
    rank_ms = rank_cpu_ms = 0.
    rank_timing = None
    wall_budget = args.wall_per_goal
    if mode == "symbolic-two":
        scheduler = FrontierScheduler(verifier, total_workers=args.cpus,
                                      fairness_every=args.fairness_every, trace=True)
    elif mode == "learned-sequential":
        ranker = ranker_class(model, args.batch_size, args.max_nodes, args.cache_capacity)
        t, cpu = time.perf_counter(), time.process_time()
        scores, rank_timing = ranker.score_frontier([c.graph for c in candidates])
        rank_ms = (time.perf_counter()-t)*1000
        rank_cpu_ms = (time.process_time()-cpu)*1000
        order = sorted(range(len(states)), key=lambda i: (-scores[i], -states[i].symbolic, i))
        priority = {i: len(states)-rank for rank, i in enumerate(order)}
        states = [SearchState(s.key, s.payload, priority[i]) for i,s in enumerate(states)]
        if wall_budget is not None:
            wall_budget = max(0., wall_budget-rank_ms/1000)
        scheduler = FrontierScheduler(verifier, total_workers=args.cpus, fairness_every=args.fairness_every, trace=True)
    else:
        ranker = ranker_class(model, args.batch_size, args.max_nodes, args.cache_capacity)
        scheduler = FrontierScheduler(verifier, build_graph=graph, score_graphs=ranker.score_frontier,
                                      total_workers=args.cpus, score_batch_size=args.score_batch_size,
                                      fairness_every=args.fairness_every, trace=True)
    result = scheduler.run(states, stop_on_first=not args.exhaustive,
                           max_wall_seconds=wall_budget, max_states=args.max_checks_per_goal)
    total_goal_ms = (time.perf_counter()-goal_started)*1000
    goal_cpu_ms = (time.process_time()-goal_cpu_started)*1000
    r = asdict(result.report)
    r["strategy"] = mode
    r["sequential_rank_ms"] = rank_ms
    r["sequential_rank_cpu_ms"] = rank_cpu_ms
    r["sequential_rank_timing"] = rank_timing
    r["end_to_end_wall_ms"] = total_goal_ms
    r["end_to_end_cpu_ms"] = goal_cpu_ms + (r["child_cpu_ms"] or 0.)
    for row in verifier.logs:
        row["end_to_end_finish_ms"] = 1000*(row.pop("finished_monotonic") - goal_started)
        row["within_goal_budget"] = (args.wall_per_goal is None or row["end_to_end_finish_ms"] <= 1000*args.wall_per_goal)
    success_times = [row["end_to_end_finish_ms"] for row in verifier.logs if row["status"] == "certified"]
    r["end_to_end_first_certificate_ms"] = min(success_times) if success_times else None
    r["certified_claims_within_budget"] = sorted({row["claim"] for row in verifier.logs
                                                 if row["status"] == "certified" and row["within_goal_budget"]})
    r["certified_claims"] = sorted({cert["claim"] for _, cert in result.certificates})
    r["certified_candidates"] = [key for key, _ in result.certificates]
    r["frontier_exhausted"] = len(result.completed) == len(candidates)
    r["candidate_count"] = len(candidates)
    r["goal"] = candidates[0].goal
    r["attempts"] = verifier.logs
    return r


def aggregate(runs, modes, repeats):
    summary = {}
    for mode in modes:
        per_rep = []
        for rep in range(repeats):
            subset = [r for r in runs if r["strategy"] == mode and r["repeat"] == rep]
            rows = {"repeat": rep, "goals": len(subset), "solved_goals": sum(bool(r["certified"]) for r in subset),
                    "distinct_claims": len({c for r in subset for c in r["certified_claims"]}),
                    "solved_goals_within_wall_budget": sum(bool(r["certified_claims_within_budget"]) for r in subset),
                    "distinct_claims_within_wall_budget": len({c for r in subset for c in r["certified_claims_within_budget"]}),
                    "proof_checks": sum(r["proof_checks"] for r in subset),
                    "unknown_checks": sum(r["status_counts"].get("unknown", 0) for r in subset),
                    "states_completed": sum(r["states_completed"] for r in subset),
                    "frontiers_exhausted": sum(r["frontier_exhausted"] for r in subset),
                    "wall_ms_sum_goals": sum(r["end_to_end_wall_ms"] for r in subset),
                    "cpu_ms_sum_goals": sum(r["end_to_end_cpu_ms"] for r in subset),
                    "fifo_dispatches": sum(r["fifo_dispatches"] for r in subset),
                    "learned_dispatches": sum(r["learned_dispatches"] for r in subset),
                    "scorer_candidates": sum(r["scorer_candidates"] for r in subset),
                    "scorer_applied": sum(r["scorer_applied"] for r in subset),
                    "scorer_stale": sum(r["scorer_stale"] for r in subset)}
            times = [r["end_to_end_first_certificate_ms"] for r in subset
                     if r["end_to_end_first_certificate_ms"] is not None]
            rows["median_ms_first_certificate_solved_goals"] = statistics.median(times) if times else None
            per_rep.append(rows)
        summary[mode] = per_rep
    return summary


def main():
    parser = argparse.ArgumentParser(description="Frozen checkpoint, actual Lean verification, matched CPU frontier A/B")
    parser.add_argument("graphs")
    parser.add_argument("manifest")
    parser.add_argument("checkpoint")
    parser.add_argument("--training-report", required=True)
    parser.add_argument("--project", required=True, type=Path)
    parser.add_argument("--candidate-root", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--cpus", type=int, default=2)
    parser.add_argument("--lean-threads", type=int, default=1)
    parser.add_argument("--torch-threads", type=int, default=1)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--seed", type=int, default=17)
    parser.add_argument("--verify-timeout", type=float, default=60.)
    parser.add_argument("--wall-per-goal", type=float, default=None)
    parser.add_argument("--max-checks-per-goal", type=int, default=None)
    parser.add_argument("--max-goals", type=int, default=None)
    parser.add_argument("--exhaustive", action="store_true")
    parser.add_argument("--allow-development-overlap", action="store_true")
    parser.add_argument("--batch-size", type=int, default=32)
    parser.add_argument("--max-nodes", type=int, default=16000)
    parser.add_argument("--score-batch-size", type=int, default=32)
    parser.add_argument("--cache-capacity", type=int, default=8192)
    parser.add_argument("--fairness-every", type=int, default=8)
    parser.add_argument("--expected-toolchain", default="leanprover/lean4:v4.37.0")
    parser.add_argument("--modes", nargs="+", choices=MODES, default=list(MODES))
    args = parser.parse_args()
    if args.cpus < 2 or args.lean_threads != 1 or args.torch_threads != 1 or args.repeats < 1:
        raise ValueError("matched experiment requires >=2 pinned CPUs, one thread per worker, positive repeats")
    if args.verify_timeout <= 0 or (args.max_goals is not None and args.max_goals < 1):
        raise ValueError("invalid benchmark limits")
    args.project = args.project.resolve()
    candidate_root = (args.candidate_root or Path(args.manifest).parent).resolve()
    if (args.project/"lean-toolchain").read_text().strip() != args.expected_toolchain:
        raise ValueError("unexpected project toolchain")
    args.output.mkdir(parents=True, exist_ok=True)
    old_affinity, pinned = setup_affinity(args.cpus)
    try:
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
        import torch
        from graph_model import FrontierRanker, load_graphs, load_model
        torch.set_num_threads(1)
        torch.set_num_interop_threads(1)
        torch.use_deterministic_algorithms(True)
        started = time.perf_counter()
        graphs = load_graphs(args.graphs, allow_unlabeled=True)
        graph_load_ms = (time.perf_counter()-started)*1000
        leakage = family_audit(graphs, args.training_report, args.allow_development_overlap)
        frozen_hash = sha(args.checkpoint)
        t = time.perf_counter()
        model = load_model(args.checkpoint)
        checkpoint_ms = (time.perf_counter()-t)*1000
        if any(p.device.type != "cpu" for p in model.parameters()):
            raise RuntimeError("this benchmark is CPU-only")
        versions = subprocess.run(["lake", "env", "lean", "--version"], cwd=args.project,
                                  capture_output=True, text=True, check=True).stdout.strip()
        expected_version = args.expected_toolchain.rsplit(":v",1)[-1]
        if f"version {expected_version}," not in versions:
            raise RuntimeError("actual Lean version mismatch")
        with tempfile.TemporaryDirectory(prefix="frozen-morphism-bench-") as tmp:
            t = time.perf_counter()
            candidates, required, priority_provenance = prepare_candidates(args.manifest, graphs, Path(tmp), candidate_root)
            preparation_ms = (time.perf_counter()-t)*1000
            goals = defaultdict(list)
            for c in candidates:
                goals[c.goal].append(c)
            selected = sorted(goals)
            if args.max_goals is not None:
                random.Random(args.seed).shuffle(selected)
                selected = sorted(selected[:args.max_goals])
            runs = []
            modes = list(dict.fromkeys(args.modes))
            with (args.output/"runs.jsonl").open("w",encoding="utf-8") as journal:
                for rep in range(args.repeats):
                    order = selected[:]
                    random.Random(args.seed+rep).shuffle(order)
                    for j, goal in enumerate(order):
                        items = goals[goal][:]
                        random.Random(f"{args.seed}:{rep}:{goal}").shuffle(items)
                        shift = (rep+j)%len(modes)
                        for mode in modes[shift:]+modes[:shift]:
                            result = run_goal(mode, items, model, args, required, FrontierRanker)
                            result["repeat"] = rep
                            runs.append(result)
                            journal.write(json.dumps(result,allow_nan=False)+"\n")
                            journal.flush()
                            print(mode,goal, "checks", result["proof_checks"], "certified",len(result["certified_claims"]),
                                  "wall_ms",round(result["end_to_end_wall_ms"]),flush=True)
            report = {"checkpoint_sha256": frozen_hash, "graphs_sha256": sha(args.graphs),
                      "manifest_sha256": sha(args.manifest), "training_report_sha256": sha(args.training_report),
                      "toolchain": versions, "torch": torch.__version__, "cpu_affinity": pinned,
                      "lean_threads_per_process": args.lean_threads, "torch_threads": args.torch_threads,
                      "gpu": False, "heldout_family_audit": leakage, "graph_load_ms": graph_load_ms,
                      "checkpoint_load_ms": checkpoint_ms, "candidate_staging_ms": preparation_ms,
                      "seed": args.seed, "repeats": args.repeats, "goals": selected,
                      "exhaustive": args.exhaustive, "verify_timeout_seconds": args.verify_timeout,
                      "soft_wall_budget_seconds": args.wall_per_goal, "state_budget_per_goal": args.max_checks_per_goal,
                      "symbolic_priority_provenance": priority_provenance,
                      "summary": aggregate(runs,modes,args.repeats),
                      "scope": "actual independent Lean subprocesses, failed checks unknown, no learned pruning; graph extraction and model training costs separately accounted; CPU-only, counterbalanced strategy order"}
            if sha(args.checkpoint) != frozen_hash:
                raise RuntimeError("checkpoint changed during benchmark")
            (args.output/"report.json").write_text(json.dumps(report,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    finally:
        os.sched_setaffinity(0, old_affinity)


if __name__ == "__main__":
    main()
