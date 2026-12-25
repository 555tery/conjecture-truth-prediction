import argparse
import collections
import hashlib
import json
from pathlib import Path

import numpy as np
import torch

from fixed_geometry import load_rows, features, SEEDS
from continuity_geometry import chains, jsonl

VARIANTS=[("wl",None)]+[(f"frozen_gnn_{s}",s) for s in SEEDS]
NULL_DRAWS=64
NULL_SEED=314159
SIZE_FACTOR=2.0


def desc(P):
    P=np.asarray(P,dtype=np.float64)
    if len(P)<3:
        return None
    d=np.linalg.norm(P[:,None,:]-P[None,:,:],axis=-1)
    vals=d[np.triu_indices(len(P),1)]
    scale=np.sqrt(np.mean(vals**2))
    delta=np.diff(P,axis=0)
    length=np.linalg.norm(delta,axis=-1)
    unique=[]
    for i in range(len(P)):
        if all(d[i,j]>1e-8 for j in unique):
            unique.append(i)
    if len(unique)<3 or scale<1e-8 or np.any(length<1e-8):
        return None
    consecutive=np.sum(delta[:-1]*delta[1:],axis=1)/(length[:-1]*length[1:])
    return vals/scale,np.clip(consecutive,-1,1)


def difference(x,y):
    return float(np.sqrt(np.mean((x-y)**2)))


def path_id(path):
    return hashlib.sha256(("|".join(e["id"] for e in path)).encode()).hexdigest()


def geometry(paths,rows,cohort,include_singletons=False):
    pos={r[0]:i for i,r in enumerate(rows)}
    embs={name:features(rows,seed) for name,seed in VARIANTS}
    result=[]
    for p in paths:
        if len(p)<2 and not include_singletons:
            continue
        ids=[pos[e["id"]] for e in p]
        first=ids[0]
        raw=[p[0]["beforeGraphHash"]]+[e["afterGraphHash"] for e in p]
        assert len({(e["module"],e["theorem"],e["blockId"]) for e in p})==1
        terminal=not p[-1]["afterGoalIds"]
        nodecounts=[len(rows[first][1][0].x)]+[len(rows[i][2][0].x) for i in ids]
        goals=[len(p[0]["beforeGoalIds"])]+[len(e["afterGoalIds"]) for e in p]
        vectors={}
        for name,(X,Y) in embs.items():
            assert all(np.linalg.norm(Y[i]-X[j])<=1e-6 for i,j in zip(ids,ids[1:])), "noncontiguous embedding"
            vectors[name]=np.vstack([X[first],Y[ids]])
        result.append({"id":path_id(p),"module":p[0]["module"],"family":cohort[p[0]["module"]]["family"],
                       "theorem":p[0]["theorem"],"span":[p[0]["sourceStart"],p[-1]["sourceEnd"]],
                       "terminal":terminal,"transitions":len(p),"raw":raw,"size":np.array(nodecounts),
                       "goals":goals,"tactics":[e["tacticKind"] for e in p],"vectors":vectors})
    return result


def view(path,mode):
    cut=-1 if mode=="internal" and path["terminal"] else None
    raw=path["raw"][:cut]
    if len(set(raw))<3:
        return None
    vectors={k:v[:cut] for k,v in path["vectors"].items()}
    signatures={k:desc(v) for k,v in vectors.items()}
    if any(x is None for x in signatures.values()):
        return None
    return dict(path,shape=vectors,signatures=signatures,sizeview=path["size"][:cut],
                viewed_states=len(raw),geo_size=float(np.exp(np.mean(np.log1p(path["size"][:cut])))))


def tactic_match(a,b):
    x,y=a["tactics"],b["tactics"]
    return dict(same_sequence=x==y,set_jaccard=len(set(x)&set(y))/max(1,len(set(x)|set(y))),
                same_goal_counts=a["goals"]==b["goals"])


def nonterminal_hashes(p):
    return set(p["raw"][:-1] if p["terminal"] else p["raw"])


def pool(q,train):
    structural=[p for p in train if p["family"]!=q["family"] and p["module"]!=q["module"]
                and p["theorem"]!=q["theorem"] and p["transitions"]==q["transitions"]
                and p["viewed_states"]==q["viewed_states"] and p["terminal"]==q["terminal"]
                and 1/SIZE_FACTOR<=p["geo_size"]/q["geo_size"]<=SIZE_FACTOR]
    h=nonterminal_hashes(q)
    allowed=[p for p in structural if not h&nonterminal_hashes(p)]
    return allowed,len(structural)-len(allowed)


def score(q,p,name):
    x,y=q["signatures"][name],p["signatures"][name]
    return difference(x[0],y[0]),difference(x[1],y[1])


def top(cands,dist,k=1):
    d=np.asarray(dist)
    if not len(d):
        return []
    tol=1e-12+1e-8*max(1e-8,float(np.max(np.abs(d))))
    cut=np.partition(d,min(k,len(d))-1)[min(k,len(d))-1]
    return [i for i in range(len(cands)) if d[i]<=cut+tol]


def compact(p):
    return {**{k:p[k] for k in ("id","module","family","theorem","span","transitions","terminal","viewed_states","goals","tactics")},
            "node_counts":p["size"].tolist(),"geometric_size":p["geo_size"]}


def compare(train_all,val_all,mode):
    train=[p for r in train_all if (p:=view(r,mode)) is not None]
    val=[p for r in val_all if (p:=view(r,mode)) is not None]
    report={"view":mode,"eligible_train":len(train),"eligible_validation":len(val),
            "eligible_train_by_length":dict(collections.Counter(p["transitions"] for p in train)),
            "eligible_validation_by_length":dict(collections.Counter(p["transitions"] for p in val)),
            "excluded_known_nonterminal_overlap_candidates":0,"queries_without_candidate":0,"queries_single_candidate":0,
            "multi_candidate_queries":0,"multi_candidate_queries_ge4_transitions":0,"query_details":[]}
    byvariant=collections.defaultdict(list)
    top1_by_encoder=collections.defaultdict(dict)
    top3_by_encoder=collections.defaultdict(dict)
    rng=np.random.default_rng(NULL_SEED)
    for q in val:
        cands,overlap=pool(q,train)
        report["excluded_known_nonterminal_overlap_candidates"]+=overlap
        if len(cands)<2:
            report["queries_without_candidate" if not cands else "queries_single_candidate"]+=1
            continue
        report["multi_candidate_queries"]+=1
        report["multi_candidate_queries_ge4_transitions"]+=int(q["transitions"]>=4)
        qout={"query":compact(q),"candidate_count":len(cands),"matches":{}}
        size_dist=[difference(np.log1p(q["sizeview"]),np.log1p(p["sizeview"])) for p in cands]
        size_best=top(cands,size_dist)
        qout["size_only_baseline"]={"best_ids":[cands[i]["id"] for i in size_best],
                                    "min_distance":float(min(size_dist))}
        orders=None
        if q["viewed_states"]>=4:
            orders=[[np.r_[0,rng.permutation(np.arange(1,len(p["shape"]["wl"])-1)),len(p["shape"]["wl"])-1].astype(int)
                     for p in cands] for _ in range(NULL_DRAWS)]
        for name,_ in VARIANTS:
            scores=[score(q,p,name) for p in cands]
            d=[s[0] for s in scores]
            best=top(cands,d)
            top3=top(cands,d,3)
            top1_by_encoder[name][q["id"]]={cands[i]["id"] for i in best}
            top3_by_encoder[name][q["id"]]={cands[i]["id"] for i in top3}
            permuted=[]
            if orders is not None:
                for ordering in orders:
                    perm=[desc(p["shape"][name][order]) for p,order in zip(cands,ordering)]
                    if all(x is not None for x in perm):
                        permuted.append(min(difference(q["signatures"][name][0],x[0]) for x in perm))
            matches=[dict(compact(cands[i]),shape_distance=d[i],turn_distance=scores[i][1],is_best=i in best,
                          **tactic_match(q,cands[i])) for i in top3]
            qout["matches"][name]={"best_shape_distance":float(min(d)),
                   "mean_matched_random_candidate_distance":float(np.mean(d)),
                   "best_shape_ties":len(best),
                   "best_turn_distance":float(np.mean([scores[i][1] for i in best])),
                   "size_only_best_shape_distance":float(np.mean([d[i] for i in size_best])),
                   "size_only_top1_overlap":bool(set(best)&set(size_best)),
                   "best_same_tactic_sequence_fraction":float(np.mean([tactic_match(q,cands[i])["same_sequence"] for i in best])),
                   "random_same_tactic_sequence_fraction":float(np.mean([tactic_match(q,p)["same_sequence"] for p in cands])),
                   "permuted_candidate_order_minimum":None if not permuted else {
                       "draws":len(permuted),"mean":float(np.mean(permuted)),
                       "q05":float(np.quantile(permuted,.05)),"q95":float(np.quantile(permuted,.95)),
                       "fraction_le_observed":float(np.mean(np.asarray(permuted)<=min(d)+1e-12))},
                   "top_candidates":matches}
            byvariant[name].append(qout["matches"][name])
        report["query_details"].append(qout)
    report["summary"]={}
    for name,vals in byvariant.items():
        topids=[p for q in top1_by_encoder[name].values() for p in q]
        perm=[v["permuted_candidate_order_minimum"] for v in vals if v["permuted_candidate_order_minimum"] is not None]
        counts=collections.Counter(topids)
        report["summary"][name]={"queries":len(vals),"unique_best_queries":sum(v["best_shape_ties"]==1 for v in vals),
             "distinct_top_reference_paths":len(counts),"max_reference_reuse":max(counts.values()),
             "mean_best_shape_distance":float(np.mean([v["best_shape_distance"] for v in vals])),
             "mean_random_candidate_shape_distance":float(np.mean([v["mean_matched_random_candidate_distance"] for v in vals])),
             "mean_size_only_best_shape_distance":float(np.mean([v["size_only_best_shape_distance"] for v in vals])),
             "same_tactic_sequence_best_fraction":float(np.mean([v["best_same_tactic_sequence_fraction"] for v in vals])),
             "same_tactic_sequence_random_fraction":float(np.mean([v["random_same_tactic_sequence_fraction"] for v in vals])),
             "permutation_comparable_queries":len(perm),
             "mean_permutation_minimum_fraction_le_observed":float(np.mean([v["fraction_le_observed"] for v in perm])) if perm else None,
             "size_only_top1_overlap_queries":sum(v["size_only_top1_overlap"] for v in vals)}
    report["cross_encoder_agreement"]={}
    for name,_ in VARIANTS[1:]:
        keys=list(top1_by_encoder.get(name,{}))
        report["cross_encoder_agreement"][name]={"queries":len(keys),
            "top1_overlap_queries":sum(bool(top1_by_encoder[name][k]&top1_by_encoder["wl"][k]) for k in keys),
            "mean_top3_jaccard":float(np.mean([len(top3_by_encoder[name][k]&top3_by_encoder["wl"][k])/len(top3_by_encoder[name][k]|top3_by_encoder["wl"][k]) for k in keys])) if keys else None}
    return report


def main():
    p=argparse.ArgumentParser()
    p.add_argument("raw")
    p.add_argument("encoded")
    p.add_argument("cohort")
    a=p.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    cohort={m["module"]:m for m in json.loads(Path(a.cohort).read_text())["modules"]}
    assert {m["family"] for m in cohort.values() if m["split"]=="train"}.isdisjoint(m["family"] for m in cohort.values() if m["split"]=="validation")
    all_paths={}
    r={"experiment":"cross-family unlabeled shape candidate discovery on exact contiguous focused paths; no training",
       "ground_truth_pairs":False,"shared_transform":"not fitted: no independently established cross-theory correspondences",
       "reserved_test_read":False,"size_factor":SIZE_FACTOR,"candidate_order_null_draws":NULL_DRAWS,
       "notes":["Pairwise-distance patterns compared up to translation, orthogonal transform/reflection, and positive scale; no fitting individual pair transforms.",
                "Near-neighbor distance beats average by construction, not evidence of semantic equivalence.",
                "Temporal-order permutation null compares matched-pool minima, not semantic truth; two-step paths cannot be permuted internally.",
                "Internal view excludes common zero-goal terminal. Full view is diagnostic. No complete theorem proof claim."],
       "splits":{}}
    for split in ("train","validation"):
        paths=chains(a.raw,split)
        for path in paths:
            assert all(cohort[e["module"]]["split"]==split for e in path)
        n=sum(map(len,paths))
        rows,digest=load_rows(a.encoded,"trace-"+split,n)
        all_paths[split]=geometry(paths,rows,cohort)
        r["splits"][split]={"encoded_hash":digest,"accepted_transitions":n,
                            "path_length_histogram":dict(collections.Counter(map(len,paths))),
                            "paths_ge2_transitions":len(all_paths[split]),
                            "paths_ge4_transitions":sum(p["transitions"]>=4 for p in all_paths[split])}
    r["views"]={mode:compare(all_paths["train"],all_paths["validation"],mode) for mode in ("internal","full")}
    print(json.dumps(r,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
