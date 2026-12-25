import argparse
import collections
import hashlib
import json
from pathlib import Path
import re

import numpy as np
import torch

from continuity_geometry import chains
from fixed_geometry import features, load_rows, SEEDS

NULL_SEED = 67143
NULL_DRAWS = 99
SIZE_FACTOR = 2.0
KS = (1, 3)

GROUPS = {
    "rewrite_normalize": {"rw", "rwseq", "rewrite", "erw", "simp", "simpall", "dsimp", "unfold",
                          "change", "convert", "normcast", "pushneg", "push", "subst"},
    "introduce_context": {"intro", "intros", "rintro", "revert", "clear", "renamei", "specialize"},
    "branch_eliminate": {"cases", "cases'", "rcases", "rcases'", "induction", "induction'",
                         "bycases", "bycontra", "contrapose", "contradiction", "split", "splitifs", "obtain"},
    "apply_construct": {"exact", "exact?", "refine", "refine'", "apply", "apply?", "constructor",
                        "left", "right", "use", "exists", "rfl", "assumption", "exfalso", "congr"},
    "local_claim": {"have", "let", "suffices", "show", "replace"},
    "automation": {"omega", "linarith", "nlinarith", "aesop", "grind", "tauto", "positivity",
                   "ring", "ringnf", "normnum", "decide", "natdecide", "exactmodcast", "funprop"},
    "routing_composite": {"first", "allgoals", "anygoals", "repeat", "try", "focus", "case", "case'",
                          "next", "tacticseq", "tacticseq1indented", "tacticseqbracketed", "seq1indented"}
}


def weak_family(kind):
    tail = kind.rsplit(".",1)[-1].lower()
    tail = re.sub(r"[^a-z0-9?']", "", tail)
    if tail.startswith("tactic") and len(tail)>6 and tail not in {"tacticseq","tacticseq1indented","tacticseqbracketed"}:
        tail = tail[6:]
    for family, labels in GROUPS.items():
        if tail in labels:
            return family
    # Unrecognized metaprogram parser kinds are not a single semantic class.
    return "kind:" + kind


def jsonl(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()]


def unit(x):
    x=np.asarray(x,dtype=np.float64)
    return x / np.maximum(np.linalg.norm(x,axis=-1,keepdims=True),1e-12)


def weights(d,k):
    d=np.asarray(d,dtype=np.float64)
    if not 1<=k<=len(d):
        raise ValueError("bad k")
    cutoff=np.partition(d,k-1)[k-1]
    tol=1e-12 + 1e-9*max(1e-10,float(np.max(np.abs(d))))
    better=d<cutoff-tol
    ties=np.abs(d-cutoff)<=tol
    assert ties.any()
    mass=(k-better.sum())/ties.sum()
    assert 0 < mass <= 1+1e-12
    w=(better.astype(float)+ties*mass)/k
    assert np.isclose(w.sum(),1)
    return w


def compact(e):
    return {k:e[k] for k in ("id","module","theorem","family","tacticKind","weakFamily","sourceStart","sourceEnd",
                             "beforeGoals","afterGoals","nodesBefore","nodesAfter","edgesBefore","edgesAfter","focusOnly")}


def unchanged(e):
    return e["beforeGraphHash"]==e["afterGraphHash"]


def eligible(q,t):
    return (t["module"]!=q["module"] and t["family"]!=q["family"] and t["theorem"]!=q["theorem"]
            and not ({q["beforeGraphHash"],q["afterGraphHash"]}&{t["beforeGraphHash"],t["afterGraphHash"]})
            and t["goalDelta"]==q["goalDelta"]
            and all(1/SIZE_FACTOR <= t[k]/max(1,q[k]) <= SIZE_FACTOR for k in ("nodesBefore","nodesAfter"))
            and not unchanged(t) and not unchanged(q)
            and t["afterGoals"]>0 and q["afterGoals"]>0)


def build_records(raw,encoded,edits,cohort,split,n):
    paths=chains(raw,split)
    md={e["id"]:e for path in paths for e in path}
    assert len(md)==n
    rows,_=load_rows(encoded,"trace-"+split,n)
    erows=jsonl(Path(edits)/("edit-"+split+".jsonl"))
    enc=jsonl(Path(encoded)/("trace-"+split+".jsonl"))
    em={r["id"]:r for r in erows}
    gm={r["id"]:r for r in enc}
    assert len(em)==len(erows)==len(gm)==len(enc)==n
    assert set(md)==set(em)==set(gm)=={r[0] for r in rows}
    reps={}
    for name,seed in [("wl",None)]+[(f"gnn_{s}",s) for s in SEEDS]:
        X,Y=features(rows,seed)
        reps[name+"_before"]=unit(X)
        reps[name+"_delta"]=unit(Y-X)
    for part in ("global","local"):
        reps["edit_"+part]=unit(np.asarray([em[r[0]]["components"][part]["normalized"] for r in rows]))
    records=[]
    for i,row in enumerate(rows):
        eid=row[0]
        e=md[eid]
        assert e["accepted"] and cohort[e["module"]]["split"]==split
        before,after=gm[eid]["before"],gm[eid]["after"]
        assert all(g["schema"]=="lean-obligation-initial-state-v2" for g in (before,after))
        assert before["rootIds"] and (not after["rootIds"])==row[-1]
        assert bool(em[eid]["audit"]["terminal"])==row[-1]
        assert len(e["beforeGoalIds"])==len(before["rootIds"]) and len(e["afterGoalIds"])==len(after["rootIds"])
        record={**{k:e[k] for k in ("id","module","theorem","tacticKind","sourceStart","sourceEnd","beforeGraphHash","afterGraphHash")},
                "family":cohort[e["module"]]["family"],"weakFamily":weak_family(e["tacticKind"]),
                "beforeGoals":len(before["rootIds"]),"afterGoals":len(after["rootIds"]),
                "goalDelta":len(after["rootIds"])-len(before["rootIds"]),
                "nodesBefore":len(before["nodes"]),"nodesAfter":len(after["nodes"]),
                "edgesBefore":len(before["edges"]),"edgesAfter":len(after["edges"]),
                "focusOnly": (len(e["beforeGoalIds"])==len(e["afterGoalIds"])
                              and sorted(map(str,e["beforeGoalIds"]))==sorted(map(str,e["afterGoalIds"]))
                              and e["beforeGoalIds"]!=e["afterGoalIds"]),
                "index":i}
        records.append(record)
    assert set(reps)=={"wl_before","wl_delta","gnn_17_before","gnn_17_delta","gnn_41_before","gnn_41_delta","gnn_73_before","gnn_73_delta","edit_global","edit_local"}
    for v in reps.values():
        assert v.ndim==2 and len(v)==n and np.isfinite(v).all()
    return records,reps


def distance_rows(a,b):
    return np.sum((b-a)**2,axis=1)


def size_vector(e):
    return np.log1p(np.array([e[k] for k in ("nodesBefore","nodesAfter","edgesBefore","edgesAfter","beforeGoals","afterGoals")],dtype=float))


def permutations(train,rng):
    groups=collections.defaultdict(list)
    for i,e in enumerate(train):
        groups[(e["module"],e["goalDelta"],int(np.log2(max(1,e["nodesBefore"]))))].append(i)
    result=[]
    for _ in range(NULL_DRAWS):
        p=np.arange(len(train))
        for idx in groups.values():
            p[idx]=rng.permutation(idx)
        result.append(p)
    return np.asarray(result),[len(v) for v in groups.values()]


def summary_row(qvals, null):
    byfamily=collections.defaultdict(list)
    for family,value in qvals:
        byfamily[family].append(value)
    y=np.array([v for _,v in qvals],dtype=float)
    out={"queries":len(y),"micro":float(y.mean()),"macro_query_family":float(np.mean([np.mean(v) for v in byfamily.values()])),
         "by_query_family":{k:{"queries":len(v),"mean":float(np.mean(v))} for k,v in byfamily.items()}}
    if null is not None:
        ns=np.mean(np.stack(null),axis=0)
        out["label_permutation"]={"draws":len(ns),"mean":float(ns.mean()),"p95":float(np.quantile(ns,.95)),
                                  "fraction_ge_observed_plus_one":float((1+np.sum(ns>=y.mean()-1e-12))/(len(ns)+1))}
    return out


def compare(train,tr,queries,qu):
    methods=list(tr)+["size_only","size_delta_only","frequency_kind","frequency_family","matched_random"]
    rng=np.random.default_rng(NULL_SEED)
    permutations_idx,group_sizes=permutations(train,rng)
    labels={k:np.array([t[lab] for t in train],dtype=object) for k,lab in (("exact","tacticKind"),("family","weakFamily"))}
    values=collections.defaultdict(list)
    null=collections.defaultdict(list)
    queries_out=[]
    ref_reuse={m:collections.Counter() for m in methods}
    zero={m:{"reference":int(sum(np.linalg.norm(tr[m][e["index"]])<=1e-12 for e in train)),
             "query":int(sum(np.linalg.norm(qu[m][e["index"]])<=1e-12 for e in queries))} for m in tr}
    collision={m:{"reference_unique":len({tuple(tr[m][e["index"]]) for e in train}),
                  "query_unique":len({tuple(qu[m][e["index"]]) for e in queries}),
                  "cross_identical":len({tuple(tr[m][e["index"]]) for e in train}&{tuple(qu[m][e["index"]]) for e in queries})} for m in tr}
    excluded=collections.Counter()
    used_queries=[]
    for q in queries:
        if q["afterGoals"]==0:
            excluded["terminal_query"]+=1
            continue
        if unchanged(q):
            excluded["raw_unchanged_query"]+=1
            continue
        if q["focusOnly"]:
            excluded["focus_only_query"]+=1
            continue
        cands=[i for i,t in enumerate(train) if eligible(q,t) and not t["focusOnly"]]
        if len(cands)<max(KS):
            excluded["pool_below_3"]+=1
            continue
        used_queries.append(q)
        c=np.asarray(cands)
        ri=np.array([train[i]["index"] for i in c])
        scores={m:distance_rows(qu[m][q["index"]],tr[m][ri]) for m in tr}
        q_size=size_vector(q)
        t_size=np.stack([size_vector(train[i]) for i in c])
        scores["size_only"]=distance_rows(q_size,t_size)
        end=np.array([1,3,5])
        start=np.array([0,2,4])
        scores["size_delta_only"]=distance_rows(q_size[end]-q_size[start],t_size[:,end]-t_size[:,start])
        for m,key in (("frequency_kind","exact"),("frequency_family","family")):
            freq=collections.Counter(labels[key][c])
            scores[m]=np.array([-freq[v] for v in labels[key][c]],dtype=float)
        scores["matched_random"]=np.zeros(len(c))
        output={"query":compact(q),"pool_size":len(c),"matches":{}}
        gold={"exact":q["tacticKind"],"family":q["weakFamily"]}
        support={k:int(np.sum(labels[k][c]==gold[k])) for k in labels}
        output["support"]=support
        for m,d in scores.items():
            w1=weights(d,1)
            best=np.flatnonzero(w1)
            for j in best:
                ref_reuse[m][train[c[j]]["id"]]+=1
            w3=weights(d,3)
            # select by score then opaque id, never by labels
            top=sorted(np.flatnonzero(w3),key=lambda j:(float(d[j]),train[c[j]]["id"]))
            output["matches"][m]={"tie_count":len(best),"best_distance":float(d.min()),"top_candidates":[
                dict(compact(train[c[j]]),distance=float(d[j]),top1Weight=float(w1[j]),top3Weight=float(w3[j]))
                for j in top[:20]],"top3_tie_truncated":len(top)>20}
            for k,w in ((1,w1),(3,w3)):
                for lab,str_label in gold.items():
                    same=(labels[lab][c]==str_label).astype(float)
                    stat=float(w@same)
                    key=(m,k,lab,"all")
                    values[key].append((q["family"],stat))
                    permuted=(labels[lab][permutations_idx[:,c]]==str_label).astype(float)
                    # Frequency ranking uses labels; recompute weights under each
                    # permutation rather than treating its order as label-blind.
                    if m.startswith("frequency"):
                        count_lab="exact" if m=="frequency_kind" else "family"
                        null_scores=[]
                        for perm in permutations_idx[:,c]:
                            f=collections.Counter(labels[count_lab][perm])
                            ww=weights([-f[x] for x in labels[count_lab][perm]],k)
                            null_scores.append(float(ww@(labels[lab][perm]==str_label)))
                        ns=np.array(null_scores)
                    else:
                        ns=permuted@w
                    null[key].append(ns)
                    if support[lab]>0:
                        sup=(m,k,lab,"supported")
                        values[sup].append((q["family"],stat))
                        # Supported subset selected by observed labels; permutation
                        # reference for this subset is not exchangeable. Omit null.
        queries_out.append(output)
    report={"queries":len(queries),"scored_queries":len(used_queries),"excluded":dict(excluded),
            "query_family_counts":dict(collections.Counter(q["family"] for q in used_queries)),
            "pool_size_min":min((x["pool_size"] for x in queries_out),default=0),
            "pool_size_median":float(np.median([x["pool_size"] for x in queries_out])) if queries_out else None,
            "permutation_group_sizes":group_sizes,"zero_vector_audit":zero,"exact_vector_collision_audit":collision,
            "reference_reuse":{m:{"distinct":len(c),"max":max(c.values(),default=0)} for m,c in ref_reuse.items()},
            "metrics":{},"audit_candidates":[]}
    for (m,k,lab,subset),ls in values.items():
        report["metrics"].setdefault(m,{}).setdefault(str(k),{}).setdefault(lab,{})[subset]=summary_row(ls,null.get((m,k,lab,subset)))
    # Post-retrieval, explicitly descriptive semantic audit selection.
    # For each direct fingerprint and target family, choose one best
    # same-exact-kind and one best different-exact-kind candidate, using
    # distance and opaque id only within stratum.
    for m in ("edit_global","edit_local"):
        for fam in sorted({q["query"]["family"] for q in queries_out}):
            for same_kind in (True,False):
                pool=[]
                for q in queries_out:
                    if q["query"]["family"]!=fam: continue
                    for t in q["matches"][m]["top_candidates"]:
                        if not t["top1Weight"]: continue
                        if (t["tacticKind"]==q["query"]["tacticKind"])!=same_kind: continue
                        if any(e["sourceStart"] is None or e["sourceEnd"] is None for e in (q["query"],t)): continue
                        pool.append((t["distance"],q["query"]["id"],t["id"],q["query"],t))
                if pool:
                    d,_,_,q,t=min(pool,key=lambda x:x[:3])
                    report["audit_candidates"].append({"method":m,"same_exact_kind":same_kind,"distance":d,
                                                       "query":q,"reference":t})
    report["query_details"]=queries_out
    return report


def main():
    p=argparse.ArgumentParser()
    p.add_argument("raw")
    p.add_argument("encoded")
    p.add_argument("edits")
    p.add_argument("cohort")
    a=p.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    cohort={m["module"]:m for m in json.loads(Path(a.cohort).read_text())["modules"]}
    assert {m["family"] for m in cohort.values() if m["split"]=="train"}.isdisjoint(m["family"] for m in cohort.values() if m["split"]=="validation")
    tr,tre=build_records(a.raw,a.encoded,a.edits,cohort,"train",228)
    va,vae=build_records(a.raw,a.encoded,a.edits,cohort,"validation",344)
    assert {e["id"] for e in tr}.isdisjoint(e["id"] for e in va)
    assert {e["theorem"] for e in tr}.isdisjoint(e["theorem"] for e in va)
    report=compare(tr,tre,va,vae)
    # Tactic-kind labels are weak, syntax-only evidence, not verified
    # equivalence of transformations. No tuning, test or proof-body input.
    report.update(experiment="Cross-family fixed transition edit retrieval; exploratory, V2 train-to-validation only",
                  reserved_test_read=False,
                  direct_edit_feature_input="actual accepted before/after graph; after side requires charged tactic preview in a real search",
                  reference_count=len(tr),tactic_kind_map={k:weak_family(k) for k in sorted({e["tacticKind"] for e in tr+va})},
                  weak_labels="coarse parser tactic groups and exact parser kinds; not independent semantic correspondence",
                  caution="No verified semantic equivalence, no trained estimator, no proof-search benefit. Conditional label permutations are descriptive, not independent-event p-values; proof/event clustering and multiple comparisons remain.",
                  input_graph_sha256={s:hashlib.sha256((Path(a.raw)/("trace-"+s+".jsonl")).read_bytes()).hexdigest() for s in ("train","validation")},
                  edit_sha256={s:hashlib.sha256((Path(a.edits)/("edit-"+s+".jsonl")).read_bytes()).hexdigest() for s in ("train","validation")})
    print(json.dumps(report,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
