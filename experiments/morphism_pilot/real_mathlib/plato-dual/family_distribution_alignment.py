import argparse
import collections
import hashlib
import json
from pathlib import Path

import numpy as np
import torch

from fixed_geometry import load_rows
from continuity_geometry import chains
from cross_family_shapes import geometry, VARIANTS, desc, difference

SEED=20261225
DRAWS=64
FAMILIES=("list","nat")


def proof_key(p):
    return (p["module"],p["theorem"])


def split_proofs(paths):
    grouped=collections.defaultdict(list)
    for p in paths:
        grouped[proof_key(p)].append(p)
    anchors=[]
    heldout=[]
    for key,group in sorted(grouped.items()):
        h=hashlib.sha256(("fixed-family-proof-split-v1:"+"|".join(key)).encode()).hexdigest()
        (heldout if int(h[:8],16)%5==0 else anchors).append(group)
    return anchors,heldout


def first(groups,name):
    return np.stack([min(g,key=lambda p:(p["span"][0] if p["span"][0] is not None else 10**18,p["id"]))["vectors"][name][0] for g in groups])


def longest_internal(groups,name):
    chosen=[]
    for g in groups:
        p=max(g,key=lambda p:(len(p["raw"])-int(p["terminal"]),-(p["span"][0] if p["span"][0] is not None else 10**18),p["id"]))
        P=p["vectors"][name][:-1] if p["terminal"] else p["vectors"][name]
        raw=p["raw"][:-1] if p["terminal"] else p["raw"]
        if len(P)<2 or len(set(raw))<2:
            continue
        chosen.append(P)
    return chosen


def pca(A,B):
    X=np.vstack((A,B))
    center=X.mean(axis=0)
    _,s,Vt=np.linalg.svd(X-center,full_matrices=False)
    rank=int(np.sum(s>max(1e-12,s[0]*1e-9)))
    d=min(8,len(A)-1,len(B)-1,rank)
    if d<2:
        return None
    return center,Vt[:d].T,rank


def axes(X):
    C=(X-X.mean(axis=0)).T@(X-X.mean(axis=0))/max(1,len(X)-1)
    vals,U=np.linalg.eigh(C)
    vals,U=vals[::-1],U[:,::-1]
    for j in range(len(vals)):
        i=np.argmax(np.abs(U[:,j]))
        if U[i,j]<0:
            U[:,j]*=-1
    return vals,U


def fit(A,B):
    va,Ua=axes(A)
    vb,Ub=axes(B)
    if va.sum()<1e-20 or vb.sum()<1e-20:
        return None
    ma,mb=A.mean(0),B.mean(0)
    Q=Ua@Ub.T
    s=float(np.sqrt(vb.sum()/va.sum()))
    return ma,mb,s,Q,va,vb


def ed(A,B):
    d=lambda U,V: float(np.linalg.norm(U[:,None,:]-V[None,:,:],axis=-1).mean())
    return max(0.,d(A,B)-.5*d(A,A)-.5*d(B,B))


def eval_map(A,B,PA,PB,ma,mb,s,Q):
    AA=(A-ma)@Q*s+mb
    da=np.stack([(x[-1]-x[0])/(len(x)-1) for x in PA]) if PA else None
    db=np.stack([(x[-1]-x[0])/(len(x)-1) for x in PB]) if PB else None
    return {"initial_energy_distance":ed(AA,B),
            "initial_centroid_distance":float(np.linalg.norm(AA.mean(0)-B.mean(0))),
            "proof_mean_nonterminal_displacement_energy_distance":ed(da@Q*s,db) if da is not None and db is not None else None,
            "source_displacement_proofs":len(PA),"target_displacement_proofs":len(PB)}


def summarize(xs):
    return {k:{"mean":float(np.mean(v)),"q05":float(np.quantile(v,.05)),"q95":float(np.quantile(v,.95))}
            for k in ("initial_energy_distance","initial_centroid_distance","proof_mean_nonterminal_displacement_energy_distance")
            if (v:=[r[k] for r in xs if r[k] is not None])}


def run_one(groups,name):
    A0,A1,B0,B1=groups
    if min(map(len,groups))<3:
        return {"status":"insufficient independent anchor or heldout proofs"}
    A,B=first(A0,name),first(B0,name)
    muP=pca(A,B)
    if muP is None:
        return {"status":"degenerate common anchor PCA"}
    m,P,rank=muP
    proj=lambda X:(X-m)@P
    A,B=proj(A),proj(B)
    HA,HB=proj(first(A1,name)),proj(first(B1,name))
    PA=[proj(x) for x in longest_internal(A1,name)]
    PB=[proj(x) for x in longest_internal(B1,name)]
    params=fit(A,B)
    if params is None:
        return {"status":"degenerate family covariance"}
    ma,mb,s,Q,va,vb=params
    d=A.shape[1]
    I=np.eye(d)
    z=np.zeros(d)
    report={"status":"exploratory_unpaired","dimension":d,"anchor_rank":rank,"isotropic_scale":s,
            "anchor_eigenvalues_source":va.tolist(),"anchor_eigenvalues_target":vb.tolist(),
            "identity":eval_map(HA,HB,PA,PB,z,z,1.,I),
            "translation_only":eval_map(HA,HB,PA,PB,ma,mb,1.,I),
            "translation_and_scale":eval_map(HA,HB,PA,PB,ma,mb,s,I),
            "shared_covariance_axis_map":eval_map(HA,HB,PA,PB,ma,mb,s,Q)}
    rng=np.random.default_rng(SEED)
    random=[]
    shuffle=[]
    allx=np.vstack((A,B))
    for _ in range(DRAWS):
        Z=rng.standard_normal((d,d))
        R,T=np.linalg.qr(Z)
        R=R@np.diag(np.sign(np.diag(T)))
        random.append(eval_map(HA,HB,PA,PB,ma,mb,s,R))
        ids=rng.permutation(len(allx))
        unpaired=fit(allx[ids[:len(A)]],allx[ids[len(A):]])
        if unpaired is not None:
            a,b,t,U,_,_=unpaired
            shuffle.append(eval_map(HA,HB,PA,PB,a,b,t,U))
    report["random_rotation"]=summarize(random)
    report["shuffled_family_assignment"]=summarize(shuffle)
    report["null_draws"]={"random":len(random),"shuffled":len(shuffle)}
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
    paths=chains(a.raw,"train")
    assert all(cohort[e["module"]]["split"]=="train" for path in paths for e in path)
    rows,digest=load_rows(a.encoded,"trace-train",sum(map(len,paths)))
    P=geometry(paths,rows,cohort,include_singletons=True)
    groups=[]
    for f in FAMILIES:
        groups.extend(split_proofs([p for p in P if p["family"]==f]))
    A0,A1,B0,B1=groups
    distinct=[{proof_key(g[0]) for g in G} for G in groups]
    assert sum(map(len,distinct))==len(set.union(*distinct))
    report={"experiment":"unpaired family distribution alignment, one shared affine similarity map per fixed representation",
            "family_direction":FAMILIES,"train_anchor_proofs":[len(A0),len(B0)],"train_heldout_proofs":[len(A1),len(B1)],
            "encoded_train_digest":digest,"validation_and_reserve_not_read":True,"semantic_correspondence_labels":False,
            "notes":["Initial state means earliest observed focused path state per theorem, not proof start.",
                     "Covariance axes matched by eigenvalue rank and deterministic sign convention; repeated/near-repeated eigenvalues make axes unidentifiable.",
                     "PCA and similarity map fitted solely on hashed proof-level training anchors. Displacements from heldout longest nonterminal segment use same map, no refit.",
                     "No paired labels: shuffle destroys family membership only. Distribution alignment does not establish theorem morphisms, correspondence retrieval, or proof transfer.",
                     "Coordinate-invariant within-trajectory shapes cannot change under a single global similarity map. Shape discovery is separate."],
            "variants":{name:run_one(groups,name) for name,_ in VARIANTS}}
    print(json.dumps(report,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
