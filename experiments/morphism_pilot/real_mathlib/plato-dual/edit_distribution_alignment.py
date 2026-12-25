import argparse
import collections
import hashlib
import json
from pathlib import Path

import numpy as np
import torch

from fixed_geometry import features, load_rows, SEEDS
from continuity_geometry import chains, jsonl
from family_distribution_alignment import split_proofs, pca, fit, ed, proof_key
from shared_gnn import stable, BUCKETS, ROUNDS

FAMILIES=("list","nat")
DRAWS=64
SEED=20261225
SIZE_FACTOR=2.0


def signed_wl_counts(g):
    nodes=g["nodes"]
    adj=[[] for _ in nodes]
    for e in g["edges"]:
        i,j=e["a"],e["b"]
        k=stable([e["kind"],e.get("index")])
        adj[i].append(("out",k,j))
        adj[j].append(("in",k,i))
    labels=[stable(n) for n in nodes]
    hist=[]
    for r in range(ROUNDS+1):
        v=np.zeros(BUCKETS,dtype=np.float64)
        for label in labels:
            v[int(label[:16],16)%BUCKETS]+=1
        hist.append(v)
        if r<ROUNDS:
            labels=[stable([v,sorted((d,k,labels[j]) for d,k,j in adj[i])]) for i,v in enumerate(labels)]
    return np.concatenate(hist)


def unit(x):
    x=np.asarray(x,dtype=np.float64)
    n=np.linalg.norm(x)
    return x/n if n>1e-15 else np.zeros_like(x)


def direct_components(row):
    return {f"typed_{k}":np.asarray(row["components"][k]["normalized"],dtype=np.float64)
            for k in ("global","local")}


def data(raw,enc,edit,cohort):
    paths=chains(raw,"train")
    assert all(cohort[e["module"]]["split"]=="train" for p in paths for e in p)
    n=sum(map(len,paths))
    rows,digest=load_rows(enc,"trace-train",n)
    id_to_pos={r[0]:i for i,r in enumerate(rows)}
    direct={}
    for r in jsonl(Path(edit)/"edit-train.jsonl"):
        assert r["id"] not in direct
        vv=direct_components(r)
        assert all(x.ndim==1 and len(x)>0 and np.all(np.isfinite(x)) and (np.linalg.norm(x)<1e-12 or abs(np.linalg.norm(x)-1)<1e-5) for x in vv.values())
        assert bool(r["audit"]["terminal"])==bool(rows[id_to_pos[r["id"]]][-1])
        direct[r["id"]]=vv
    assert set(direct)==set(id_to_pos)
    representations={}
    for k in sorted(next(iter(direct.values()))):
        representations[k]=np.stack([direct[r[0]][k] for r in rows])
    signed={}
    for r in jsonl(Path(enc)/"trace-train.jsonl"):
        assert r["id"] not in signed
        signed[r["id"]]=unit(signed_wl_counts(r["after"])-signed_wl_counts(r["before"]))
    assert set(signed)==set(id_to_pos)
    representations["signed_wl_counts"]=np.stack([signed[r[0]] for r in rows])
    for name,seed in [("old_wl_state_delta",None)]+[(f"old_frozen_gnn_delta_{s}",s) for s in SEEDS]:
        X,Y=features(rows,seed)
        representations[name]=Y-X
    P=[]
    for path in paths:
        ids=[id_to_pos[e["id"]] for e in path]
        hashes=[path[0]["beforeGraphHash"]]+[e["afterGraphHash"] for e in path]
        assert len({(e["module"],e["theorem"],e["blockId"]) for e in path})==1
        term=not path[-1]["afterGoalIds"]
        count=[len(rows[ids[0]][1][0].x)]+[len(rows[i][2][0].x) for i in ids]
        P.append({"id": hashlib.sha256("|".join(e["id"] for e in path).encode()).hexdigest(),
                  "module":path[0]["module"],"theorem":path[0]["theorem"],
                  "family":cohort[path[0]["module"]]["family"],"terminal":term,
                  "hashes":hashes,"counts":np.array(count,dtype=np.float64),
                  "tactics":[e["tacticKind"] for e in path],
                  "edits":{k:X[ids] for k,X in representations.items()}})
    return P,digest,{k:{"dimension":v.shape[1],"zero_edits":int((np.linalg.norm(v,axis=1)<1e-12).sum()),
                      "mean_norm":float(np.linalg.norm(v,axis=1).mean())} for k,v in representations.items()}


def restrict(path,mode):
    cut=-1 if mode=="internal" and path["terminal"] else None
    return {**path,"edits":{k:X[:cut] for k,X in path["edits"].items()},
            "used_counts":path["counts"][:cut],"used_hashes":path["hashes"][:cut],
            "used_tactics":path["tactics"][:cut]}


def proof_means(groups,name,mode):
    out=[]
    ids=[]
    for group in groups:
        xs=[restrict(p,mode)["edits"][name] for p in group]
        if sum(map(len,xs)):
            out.append(np.vstack(xs).mean(0))
            ids.append(proof_key(group[0]))
    if not out:
        return None,ids
    return np.stack(out),ids


def trajectory_paths(groups,name,mode,proj):
    items=[]
    for group in groups:
        for p in group:
            rr=restrict(p,mode)
            X=rr["edits"][name]
            if len(X)<2 or len(set(rr["used_hashes"]))<3:
                continue
            if np.any(~np.isfinite(X)) or np.all(np.linalg.norm(X,axis=1)<1e-12):
                continue
            items.append(dict(rr,Z=proj(X),geo_size=float(np.exp(np.mean(np.log1p(rr["used_counts"]))))))
    return items


def nonterminal_hashes(p):
    return set(p["hashes"][:-1] if p["terminal"] else p["hashes"])


def matches(A,B):
    output=[]
    excluded_overlap=0
    for a in A:
        candidates=[]
        for b in B:
            if a["theorem"]==b["theorem"] or a["family"]==b["family"] or len(a["Z"])!=len(b["Z"]) or a["terminal"]!=b["terminal"]:
                continue
            if not 1/SIZE_FACTOR<=a["geo_size"]/b["geo_size"]<=SIZE_FACTOR:
                continue
            if nonterminal_hashes(a)&nonterminal_hashes(b):
                excluded_overlap+=1
                continue
            candidates.append(b)
        output.append((a,candidates))
    return output,excluded_overlap


def rmse(X,Y):
    return float(np.sqrt(np.mean((X-Y)**2)))


def summarize_match(pools,transform,include_examples=False):
    result=[]
    examples=[]
    for a,bs in pools:
        if len(bs)<2:
            continue
        P=transform(a["Z"])
        D=np.array([rmse(P,b["Z"]) for b in bs])
        C=np.array([rmse(np.cumsum(P,axis=0),np.cumsum(b["Z"],axis=0)) for b in bs])
        size=np.array([rmse(np.log1p(a["used_counts"]),np.log1p(b["used_counts"])) for b in bs])
        tol=1e-12+1e-8*max(float(D.max()),1e-8)
        best=np.flatnonzero(D<=D.min()+tol)
        st=1e-12+1e-8*max(float(size.max()),1e-8)
        sb=np.flatnonzero(size<=size.min()+st)
        result.append((proof_key(a),{"edit_nearest":float(D.min()),"edit_random":float(D.mean()),
            "edit_size_baseline":float(D[sb].mean()),"cumulative_at_edit_nearest":float(C[best].mean()),
            "cumulative_random":float(C.mean()),"same_tactic_sequence_best":float(np.mean([a["used_tactics"]==bs[i]["used_tactics"] for i in best])),
            "same_tactic_sequence_random":float(np.mean([a["used_tactics"]==b["used_tactics"] for b in bs])),
            "unique_best":float(len(best)==1)}))
        if include_examples:
            examples.append({"source":a["theorem"],"source_path":a["id"],"transitions":len(a["Z"]),
                "terminal":a["terminal"],"candidate_count":len(bs),
                "best":[{"target":bs[i]["theorem"],"target_path":bs[i]["id"],"edit_rmse":float(D[i]),
                         "cumulative_rmse":float(C[i]),"same_tactic_sequence":a["used_tactics"]==bs[i]["used_tactics"]} for i in best]})
    if not result:
        return {"queries":0,"query_proofs":0}
    by=collections.defaultdict(list)
    for p,v in result:
        by[p].append(v)
    keylist=list(result[0][1])
    macro={k:float(np.mean([np.mean([v[k] for v in vals]) for vals in by.values()])) for k in keylist}
    return dict(queries=len(result),query_proofs=len(by),proof_macro_average=macro,
                **({"evaluator_only_best_matches":examples} if include_examples else {}))


def apply_params(X,ma,mb,s,Q):
    return (X-ma)@Q*s+mb


def eval_map(A,B,pools,ma,mb,s,Q,examples=False):
    trans=lambda X:apply_params(X,ma,mb,s,Q)
    return {"heldout_proof_mean_energy_distance":ed(trans(A),B),
            "heldout_proof_mean_centroid_distance":float(np.linalg.norm(trans(A).mean(0)-B.mean(0))),
            "matched_path_geometry":summarize_match(pools,trans,include_examples=examples)}


def null_summary(reports):
    out={}
    for key in ("heldout_proof_mean_energy_distance","heldout_proof_mean_centroid_distance"):
        x=[r[key] for r in reports]
        out[key]={"mean":float(np.mean(x)),"q05":float(np.quantile(x,.05)),"q95":float(np.quantile(x,.95))}
    for key in ("edit_nearest","cumulative_at_edit_nearest"):
        x=[r["matched_path_geometry"]["proof_macro_average"][key] for r in reports if r["matched_path_geometry"]["queries"]]
        out[key]=({"mean":float(np.mean(x)),"q05":float(np.quantile(x,.05)),"q95":float(np.quantile(x,.95))} if x else None)
    return out


def align(groups,name,mode):
    A0,A1,B0,B1=groups
    data=[proof_means(G,name,mode) for G in groups]
    ns=[len(ids) for _,ids in data]
    if min(ns)<3:
        return {"status":"insufficient independent proof means","n_proofs":ns}
    A,HA,B,HB=[x for x,_ in data]
    anchor_values={x.tobytes() for x in np.vstack((A,B))}
    heldout_values=[x.tobytes() for x in np.vstack((HA,HB))]
    exact_overlap=sum(x in anchor_values for x in heldout_values)
    anchor_hashes=set().union(*(nonterminal_hashes(p) for G in (A0,B0) for g in G for p in g))
    heldout_hashes=set().union(*(nonterminal_hashes(p) for G in (A1,B1) for g in G for p in g))
    frame=pca(A,B)
    if frame is None:
        return {"status":"degenerate anchor PCA","n_proofs":ns}
    m,P,rank=frame
    proj=lambda X:X@P
    A,B,HA,HB=map(proj,(A,B,HA,HB))
    params=fit(A,B)
    if params is None:
        return {"status":"degenerate family covariance","n_proofs":ns}
    ma,mb,s,Q,va,vb=params
    d=A.shape[1]
    I=np.eye(d);z=np.zeros(d)
    PA=trajectory_paths(A1,name,mode,proj)
    PB=trajectory_paths(B1,name,mode,proj)
    pools,overlap=matches(PA,PB)
    report={"status":"exploratory_unpaired","n_proofs":ns,"dimension":d,"anchor_rank":rank,
            "isotropic_scale":s,"source_eigenvalues":va.tolist(),"target_eigenvalues":vb.tolist(),
            "exact_heldout_proof_mean_overlap_anchor":exact_overlap,"raw_nonterminal_state_hash_overlap_anchor_heldout":len(anchor_hashes&heldout_hashes),
            "matched_path_audit":{"source_paths":len(PA),"target_paths":len(PB),
                "zero_candidates":sum(not bs for _,bs in pools),"singleton_candidates":sum(len(bs)==1 for _,bs in pools),
                "multi_candidates":sum(len(bs)>=2 for _,bs in pools),"overlap_excluded":overlap},
            "controls":{"identity":eval_map(HA,HB,pools,z,z,1.,I),
                        "translation":eval_map(HA,HB,pools,ma,mb,1.,I),
                        "translation_scale":eval_map(HA,HB,pools,ma,mb,s,I),
                        "translation_rotation":eval_map(HA,HB,pools,ma,mb,1.,Q),
                        "rotation_only":eval_map(HA,HB,pools,z,z,1.,Q),
                        "scale_only":eval_map(HA,HB,pools,z,z,s,I),
                        "shared_map":eval_map(HA,HB,pools,ma,mb,s,Q,True)}}
    rng=np.random.default_rng(SEED)
    random=[];shuffle=[]
    allx=np.vstack((A,B))
    for _ in range(DRAWS):
        R,T=np.linalg.qr(rng.standard_normal((d,d)))
        R=R@np.diag(np.sign(np.diag(T)))
        random.append(eval_map(HA,HB,pools,ma,mb,s,R))
        ids=rng.permutation(len(allx))
        p=fit(allx[ids[:len(A)]],allx[ids[len(A):]])
        if p is not None:
            u,v,t,S,_,_=p
            shuffle.append(eval_map(HA,HB,pools,u,v,t,S))
    report["random_rotation"]=null_summary(random)
    report["shuffled_domain_assignment"]=null_summary(shuffle) if shuffle else None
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
    assert {m["family"] for m in cohort.values() if m["split"]=="train"}==set(FAMILIES)
    paths,digest,representation_audit=data(a.raw,a.encoded,a.edits,cohort)
    groups=[]
    for f in FAMILIES:
        groups.extend(split_proofs([p for p in paths if p["family"]==f]))
    keys=[{proof_key(g[0]) for g in G} for G in groups]
    assert len(set.union(*keys))==sum(map(len,keys))
    result={"experiment":"fixed typed edit-vector family distribution alignment with matched contiguous paths; no training or semantic correspondence labels",
        "family_direction":FAMILIES,"encoded_train_digest":digest,"heldout_split_within_train":True,
        "validation_features_used_by_alignment":False,"reserve_read":False,"representation_audit":representation_audit,
        "hashed_proof_group_counts":list(map(len,groups)),"size_factor":SIZE_FACTOR,
        "null_draws":DRAWS,"views":{},
        "notes":["One shared affine similarity map per fixed representation and predeclared view, fitted only on proof-mean anchor edit vectors.",
                 "Primary internal view excludes terminal transitions; full diagnostic retains them. Individual paths are never stitched across proof blocks.",
                 "Trajectory candidate pools cross family, match step count, original termination status and size factor two, exclude shared raw nonterminal state hashes. Scores are unlabeled nearest-neighbor distances, NOT proof/morphism accuracy.",
                 "Signed WL baseline subtracts raw typed neighborhood histograms then unit normalizes the edit, unlike old normalized-state embedding subtraction.",
                 "Pooled anchor PCA provides basis only; edit vectors are linearly projected without subtracting state/step means, preserving zero edit origin.",
                 "Distribution distances across representations have different units; compare controls within a representation, not raw values across embeddings."]}
    for mode in ("internal","full"):
        result["views"][mode]={k:align(groups,k,mode) for k in representation_audit}
    print(json.dumps(result,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
