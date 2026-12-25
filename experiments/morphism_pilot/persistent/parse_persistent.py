import json
from collections import Counter, defaultdict
from pathlib import Path
import sys

source, destination = map(Path, sys.argv[1:3])
destination.mkdir(parents=True, exist_ok=True)
rows, queries = [], []
for line in source.read_text().splitlines():
    for prefix, dest in (("PERSIST_ROW ", rows), ("PERSIST_QUERY ", queries)):
        if prefix in line:
            record, _ = json.JSONDecoder().raw_decode(line.split(prefix, 1)[1])
            dest.append(record)
assert queries, "missing query summaries"
assert all(x["split"] in {"train", "val"} for x in queries + rows), "hidden split forbidden"
allowed = {"propext", "Classical.choice", "Quot.sound"}
by_target = defaultdict(list)
for r in rows:
    by_target[r["targetId"]].append(r)
    assert r["coldWarm"] == "warm" and r["elapsedNanos"] >= r["proofCheckNanos"] >= 0
    assert r["rawHeartbeats"] >= 0 and r["environmentFingerprint"] != "unrecorded"
    if r["success"]:
        assert r["status"] == "certified" and r["verified"] and r["kernelChecked"]
        assert set(r["axioms"]) <= allowed and r["query"] not in r["proofDirectDependencies"]
    assert r["selectedSourceUsed"] == (r["candidate"] in r["proofDirectDependencies"])
assert len({q["query"] for q in queries}) == len(queries)
unstable, incomplete = [], []
for q in queries:
    group = by_target.pop(q["query"], [])
    if q["status"] != "completed_slate":
        assert not group
        incomplete.append(q["query"])
        continue
    assert q["tested"] * q["repeats"] == len(group)
    assert q["warmupPasses"] == 1 and q["repeats"] == 5
    assert q["certifiedAttempts"] == sum(r["success"] for r in group)
    assert all(r["environmentFingerprint"] == q["environmentFingerprint"] for r in group)
    candidate_sets = []
    for rep in range(q["repeats"]):
        rep_rows = [r for r in group if r["repeat"] == rep]
        assert sorted(r["order"] for r in rep_rows) == list(range(q["tested"]))
        assert sorted(r["position"] for r in rep_rows) == list(range(q["tested"]))
        assert all(r["runIndex"] == rep*q["tested"]+r["order"] for r in rep_rows)
        candidate_sets.append({r["candidateId"]: (r["position"], r["features"]) for r in rep_rows})
        assert len(candidate_sets[-1]) == q["tested"], "duplicate candidate in frozen slate"
    assert all(c == candidate_sets[0] for c in candidate_sets)
    if any(r["status"] == "global_budget_exhausted" or r["elapsedNanos"] == 0 for r in group):
        incomplete.append(q["query"])
    for candidate in candidate_sets[0]:
        successes = {r["success"] for r in group if r["candidateId"] == candidate}
        if len(successes) > 1:
            unstable.append((q["query"], candidate))
assert not by_target, "row without query summary"
summary = {
    "schema": "persistent-meta-candidate-trace-v1",
    "timing": "monotonic wall nanoseconds; includes save/restore, apply, stock solveByElim, kernel+axiom check; excludes imports, feature generation, warmup, logging, policy overhead",
    "scope": "train/validation diagnostics only; not held-out policy evaluation",
    "targets": len(queries), "rows": len(rows), "statusCounts": dict(Counter(r["status"] for r in rows)),
    "certifiedAttempts": sum(r["success"] for r in rows),
    "certifiedDistinctPairs": len({(r["targetId"], r["candidateId"]) for r in rows if r["success"]}),
    "unstableCandidatePairs": unstable, "incompleteTargets": incomplete,
    "completeStableForReplay": not unstable and not incomplete,
    "hiddenLabelsGenerated": False,
}
for name, data in (("rows", rows), ("queries", queries)):
    (destination / f"persistent-{name}.jsonl").write_text("".join(json.dumps(x) + "\n" for x in data))
(destination / "persistent-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
