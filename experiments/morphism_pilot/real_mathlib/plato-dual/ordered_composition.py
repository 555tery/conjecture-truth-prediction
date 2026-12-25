import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

import numpy as np
import torch

from continuity_geometry import chains
from edit_analogy import build_records, jsonl, unit, weights

LENGTHS = (2, 3, 4)
SEED = 58194


def windows(paths, records, length):
    by_id = {r["id"]: r for r in records}
    result = []
    for path in paths:
        for start in range(len(path) - length + 1):
            events = path[start:start + length]
            rows = [by_id[e["id"]] for e in events]
            if any(not r["afterGoals"] or r["focusOnly"] for r in rows):
                continue
            result.append({
                "id": ":".join(r["id"] for r in rows),
                "ids": [r["id"] for r in rows],
                "module": rows[0]["module"], "family": rows[0]["family"], "theorem": rows[0]["theorem"],
                "sourceStart": rows[0]["sourceStart"], "sourceEnd": rows[-1]["sourceEnd"],
                "hashes": sorted({r[k] for r in rows for k in ("beforeGraphHash", "afterGraphHash")}),
                "sizes": [rows[0]["nodesBefore"]] + [r["nodesAfter"] for r in rows],
                "goals": [rows[0]["beforeGoals"]] + [r["afterGoals"] for r in rows],
                "edges": [rows[0]["edgesBefore"]] + [r["edgesAfter"] for r in rows],
                "kinds": [r["tacticKind"] for r in rows], "families": [r["weakFamily"] for r in rows],
                "indices": [r["index"] for r in rows]})
    return result


def eligible(q, t):
    return (q["family"] != t["family"] and q["module"] != t["module"]
            and q["theorem"] != t["theorem"] and not set(q["hashes"]) & set(t["hashes"])
            and np.array_equal(np.diff(q["goals"]), np.diff(t["goals"]))
            and all(0.5 <= a/max(1,b) <= 2.0 for a,b in zip(t["sizes"],q["sizes"])))


def representations(paths, reps):
    if not paths:
        return {}
    ix = np.array([p["indices"] for p in paths])
    out = {}
    for name, a in reps.items():
        x = a[ix]
        if name.endswith("_before"):
            out[name + "_initial"] = x[:,0,:]
            continue
        out[name + "_ordered"] = x.reshape(len(x),-1) / np.sqrt(x.shape[1])
        out[name + "_bag"] = unit(x.sum(axis=1))
        out[name + "_reverse"] = x[:,::-1,:].reshape(len(x),-1) / np.sqrt(x.shape[1])
    out["size_path"] = np.log1p(np.array([p["sizes"]+p["edges"]+p["goals"] for p in paths],float))
    return out


def label_score(a,b):
    n = len(a)
    return np.array([float(a==b), sum(x==y for x,y in zip(a,b))/n,
                     sum((Counter(a)&Counter(b)).values())/n])


def summarize(values, groups, baseline):
    if not len(values):
        return None
    a = np.asarray(values)
    b = np.asarray(baseline)
    indices = defaultdict(list)
    for i,g in enumerate(groups):
        indices[g].append(i)
    group_means = np.array([a[ix].mean(axis=0) for ix in indices.values()])
    diffs = np.array([(a[ix]-b[ix]).mean(axis=0) for ix in indices.values()])
    rng = np.random.default_rng(SEED)
    boots = diffs[rng.integers(len(diffs),size=(999,len(diffs)))].mean(axis=1)
    return {"queries":len(a), "proof_clusters":len(diffs), "micro":a.mean(axis=0).tolist(),
            "macro_theorem":group_means.mean(axis=0).tolist(),
            "macro_delta_vs_matched_random":diffs.mean(axis=0).tolist(),
            "cluster_bootstrap_delta_95":np.quantile(boots,[.025,.975],axis=0).tolist() if len(diffs)>=5 else None}


def compare(train, tr, valid, va):
    results = defaultdict(list)
    groups, details = [], []
    pool_sizes=[]
    for i,q in enumerate(valid):
        candidates = [j for j,t in enumerate(train) if eligible(q,t)]
        if len(candidates)<3:
            continue
        pool_sizes.append(len(candidates))
        groups.append(q["module"]+":"+q["theorem"])
        scores = {"matched_random":np.zeros(len(candidates))}
        for name,a in va.items():
            if name.endswith("_reverse"):
                continue
            scores[name] = np.sum((tr[name][candidates]-a[i])**2,axis=1)
            if name.endswith("_ordered"):
                rn=name[:-len("_ordered")]+"_reverse"
                scores[rn] = np.sum((tr[rn][candidates]-a[i])**2,axis=1)
        for lab in ("kinds","families"):
            labels = np.array([label_score(q[lab],train[j][lab]) for j in candidates])
            for name,d in scores.items():
                w = weights(d,1)
                results[lab,name].append(w @ labels)
        matches={}
        for name,d in scores.items():
            order=sorted(range(len(candidates)),key=lambda j:(float(d[j]),train[candidates[j]]["id"]))[:3]
            matches[name]=[{"id":train[candidates[j]]["id"],"distance":float(d[j])} for j in order]
        details.append({"query":q, "pool_size":len(candidates), "matches":matches,
                        "exact_kind_support":sum(q["kinds"]==train[j]["kinds"] for j in candidates),
                        "exact_family_support":sum(q["families"]==train[j]["families"] for j in candidates)})
    return {"train_windows":len(train),"validation_windows":len(valid),"scored_queries":len(groups),
            "pool_size_min":min(pool_sizes,default=0),"pool_size_median":float(np.median(pool_sizes)) if pool_sizes else None,
            "metrics":{lab:{name:summarize(v,groups,results[lab,"matched_random"])
                           for (l,name),v in results.items() if l==lab} for lab in ("kinds","families")},
            "query_details":details,
            "reference_windows":train}


def main():
    p=argparse.ArgumentParser()
    for k in ("raw","encoded","edits","cohort"):
        p.add_argument(k)
    a=p.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    raw=Path(a.raw)
    spec=json.loads(Path(a.cohort).read_text())
    assert json.loads((raw/"audit.json").read_text())["cohort"]==spec
    cohort={m["module"]:m for m in spec["modules"]}
    assert {m["family"] for m in cohort.values() if m["split"]=="train"}.isdisjoint(
           {m["family"] for m in cohort.values() if m["split"]=="validation"})
    assert not set(spec["reserveNotExecuted"]) & set(cohort)
    data={}
    for split in ("train","validation"):
        ps=chains(raw,split)
        n=sum(map(len,ps))
        records,reps=build_records(raw,a.encoded,a.edits,cohort,split,n)
        data[split]=(ps,records,reps)
    assert {r["theorem"] for r in data["train"][1]}.isdisjoint(r["theorem"] for r in data["validation"][1])
    report={"experiment":"Exploratory fixed multi-step edit analogies, no training or per-pair transform",
            "reserve_read":False,"label_metrics_order":["exact_sequence","position_agreement","multiset_overlap"],
            "limitations":"Retrospective after-state edits require charged previews; parser labels are weak not semantic equivalence. Overlapping windows are clustered by theorem; heuristic bootstrap is descriptive and not a multiple-testing correction.",
            "input_sha256":{s:hashlib.sha256((raw/("trace-"+s+".jsonl")).read_bytes()).hexdigest() for s in data},
            "lengths":{}}
    for n in LENGTHS:
        tr,va=[windows(data[s][0],data[s][1],n) for s in ("train","validation")]
        report["lengths"][str(n)]=compare(tr,representations(tr,data["train"][2]),va,representations(va,data["validation"][2]))
    print(json.dumps(report,allow_nan=False,indent=2))


if __name__=="__main__":
    main()
