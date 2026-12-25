import json
from collections import Counter
from pathlib import Path
import sys

root = Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows, queries = [], []
for label, filename in (("smoke", "smoke.log"), ("val", "galois-trace.log")):
    text = (root / filename).read_text()
    for line in text.splitlines():
        for prefix, destination in (("TRACE_ROW ", rows), ("TRACE_QUERY ", queries)):
            if prefix not in line:
                continue
            item, _ = json.JSONDecoder().raw_decode(line.split(prefix, 1)[1])
            assert item["split"] == label
            destination.append(item)
assert {q["task_id"] for q in queries} == {"fresh-statement-parser", "fresh-universe-parameters", "galois-restrict-unique"}
for q in queries:
    assert q["futureTargetAbsent"] and q["status"] == "completed_slate"
    slate = [r for r in rows if r["query"] == q["query"]]
    assert len(slate) == q["tested"]
    assert sum(r["status"] == "certified" for r in slate) == q["certified"]
    for r in slate:
        if r["status"] == "certified":
            assert r["kernelChecked"] and set(r["axioms"]) <= allowed
            assert r["query"] not in r["proofDirectDependencies"]
            assert r["selectedSourceUsed"] == (r["candidate"] in r["proofDirectDependencies"])
stock_exit = root / "galois-stock-exit.txt"
stock = {"status": "not_run"}
if stock_exit.exists():
    rc = int(stock_exit.read_text())
    stock = {"exitCode": rc, "status": "unknown"}
    if rc == 0:
        log = (root / "galois-stock.log").read_text()
        if "depends on axioms:" in log:
            import re
            found = re.findall(r"stockCertificate.*depends on axioms:\s*\[([^\]]*)\]", log)
            if found and set(x.strip() for x in found[0].split(",") if x.strip()) <= allowed:
                stock["status"] = "kernel_certified_allowed_axioms"
        elif "stockCertificate" in log and "does not depend on any axioms" in log:
            stock["status"] = "kernel_certified_allowed_axioms"
summary = {
    "mathlib_A_sha": "196c5943d1af9553dc818e99a03e8e0646b12e32",
    "toolchain": "leanprover/lean4:v4.37.0-rc1", "selection": "proof-inspected-feasibility",
    "hiddenLabelsGenerated": False, "statementElaboratedInA": True, "queries": queries,
    "statuses": {s: dict(Counter(r["status"] for r in rows if r["split"] == s)) for s in ("smoke", "val")},
    "selectedSourceUsedCertified": sum(r["split"] == "val" and r["status"] == "certified" and r["selectedSourceUsed"] for r in rows),
    "stock": stock,
    "scope": "historical theorem proof-obligation retrieval, not morphism-witness synthesis; old duplicate-equivalence exhaustive audit pending"
}
(root / "trace.json").write_text(json.dumps({"summary": summary, "rows": rows}, ensure_ascii=False, indent=2) + "\n")
print(json.dumps(summary, ensure_ascii=False, indent=2))
