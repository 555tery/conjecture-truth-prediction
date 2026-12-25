import argparse
import collections
import hashlib
import json
from pathlib import Path

import numpy as np
import torch
from torch.nn import functional as F

from shared_gnn import Encoder, mk_graph, batch

SEEDS=(17,41,73)
KS=(1,5,10,32)
NULL_DRAWS=32
NULL_SEED=88213


def load_rows(folder,split,n):
    path=Path(folder)/(split+".jsonl")
    rows=[]
    seen=set()
    for line in path.open():
        if not line.strip():
            continue
        r=json.loads(line)
        assert set(r)=={"id","before","after"} and r["id"] not in seen
        assert r["before"]["rootIds"]
        seen.add(r["id"])
        rows.append((r["id"],mk_graph(r["before"]),mk_graph(r["after"]),not r["after"]["rootIds"]))
    assert len(rows)==n
    return rows,hashlib.sha256(path.read_bytes()).hexdigest()


def features(rows,seed):
    if seed is None:
        return np.stack([r[1][1] for r in rows]).astype(np.float64),np.stack([r[2][1] for r in rows]).astype(np.float64)
    torch.manual_seed(seed)
    model=Encoder().eval()
    result=[]
    with torch.no_grad():
        for k in (1,2):
            graphlist=[r[k] for r in rows]
            vec=[]
            for j in range(0,len(graphlist),16):
                gs=batch([x[0] for x in graphlist[j:j+16]])
                z=F.normalize(model.proj(model.gnn.embedding(gs)),dim=-1)
                vec.append(z.cpu().numpy())
            result.append(np.concatenate(vec).astype(np.float64))
    return tuple(result)


def distance(X,Y):
    return np.sum((X[:,None,:]-Y[None,:,:])**2,axis=-1)


def tolerance(d):
    return 1e-14+1e-8*np.max(np.abs(d),axis=-1,keepdims=True)


def knn_weights(train,query,k):
    if not 1<=k<=len(train):
        raise ValueError("invalid k")
    d=distance(query,train)
    cut=np.partition(d,k-1,axis=1)[:,k-1,None]
    tol=tolerance(d)
    lower=d<cut-tol
    ties=np.abs(d-cut)<=tol
    rest=k-lower.sum(axis=1)
    assert (ties.sum(axis=1)>0).all() and (rest>0).all()
    w=lower.astype(float)+ties*rest[:,None]/ties.sum(axis=1)[:,None]
    w/=k
    assert np.allclose(w.sum(axis=1),1)
    return w,dict(k=k,mean_effective_neighbors=float((w>0).sum(axis=1).mean()),
                  tied_cutoff_queries=int(((w>0).sum(axis=1)>k).sum()),
                  exact_before_matches=int((d.min(axis=1)<=1e-22).sum()))


def group(x):
    return hashlib.sha256(np.asarray(x,dtype=np.float64).tobytes()).hexdigest()


def collisions(X,Y,terminal,TX,TY,tterminal):
    tv=np.concatenate((TX,TY[~tterminal]))
    vv=np.concatenate((X,Y[~terminal]))
    train={group(x) for x in tv}
    val=[group(x) for x in vv]
    B=[group(x) for x in X]
    A=[group(x) for x in Y]
    cnt=collections.Counter(A)
    return {"train_nonterminal_distinct":len(train),"validation_nonterminal_distinct":len(set(val)),
            "cross_split_nonterminal_exact_values":len(train&set(val)),
            "validation_nonterminal_records_overlapping_train":sum(x in train for x in val),
            "validation_before_duplicate_records":len(B)-len(set(B)),
            "validation_after_duplicate_records":len(A)-len(set(A)),
            "validation_after_duplicate_groups":sum(n>1 for n in cnt.values()),
            "largest_validation_after_group":max(cnt.values()),
            "exact_zero_validation_delta":int(np.sum(np.all(X==Y,axis=1)))}


def retrieval(P,Y,inds):
    inds=np.flatnonzero(inds)
    if not len(inds):
        return None
    d=distance(P[inds],Y)
    tol=tolerance(d)
    gold=d[np.arange(len(inds)),inds,None]
    less=(d<gold-tol).sum(axis=1)
    ties=(np.abs(d-gold)<=tol).sum(axis=1)
    assert (ties>=1).all()
    result={"strict_top1":float(np.mean(np.clip(1-less,0,ties)/ties)),
            "strict_top3":float(np.mean(np.clip(3-less,0,ties)/ties)),
            "strict_mrr":float(np.mean([np.mean(1/np.arange(l+1,l+t+1)) for l,t in zip(less,ties)])),
            "tied_gold":float(np.mean(ties>1)),
            "queries":len(inds),"pool_size":len(Y)}
    min_d=d.min(axis=1,keepdims=True)
    best=np.abs(d-min_d)<=tol
    groups=np.array([group(y) for y in Y])
    result["same_embedding_top1"]=float(np.mean((best&(groups[inds,None]==groups[None,:])).sum(axis=1)/best.sum(axis=1)))
    return result


def quality(pred,X,Y,terminal):
    true=Y-X
    err=np.sum((pred-true)**2,axis=1)
    base=np.sum(true**2,axis=1)
    pn=np.linalg.norm(pred,axis=1)
    tn=np.sqrt(base)
    out={}
    for name,inds in (("all",np.ones(len(X),bool)),("nonterminal",~terminal),("terminal",terminal)):
        if not inds.any():
            out[name]=None
            continue
        active=inds&(pn>1e-12)&(tn>1e-12)
        cos=(pred[active]*true[active]).sum(axis=1)/(pn[active]*tn[active])
        eps=1e-14+1e-8*np.maximum(err[inds],base[inds])
        out[name]={"n":int(inds.sum()),"mean_squared_vector_error":float(err[inds].mean()),
                   "zero_baseline_squared_error":float(base[inds].mean()),
                   "relative_sse_vs_zero":float(err[inds].sum()/base[inds].sum()) if base[inds].sum()>1e-24 else None,
                   "mean_cosine_nonzero":float(cos.mean()) if len(cos) else None,
                   "cosine_queries":int(active.sum()),"mean_predicted_norm":float(pn[inds].mean()),
                   "mean_target_norm":float(tn[inds].mean()),
                   "win_vs_zero":int((err[inds]<base[inds]-eps).sum()),
                   "tie_vs_zero":int((np.abs(err[inds]-base[inds])<=eps).sum()),
                   "retrieval":retrieval(X+pred,Y,inds)}
    return out


def null_summary(reports):
    result={}
    for subset in ("all","nonterminal","terminal"):
        valid=[r[subset] for r in reports if r[subset] is not None]
        if not valid:
            result[subset]=None
            continue
        metrics={}
        for key in ("relative_sse_vs_zero","mean_cosine_nonzero","win_vs_zero",
                    "strict_top1","strict_mrr","same_embedding_top1"):
            vals=[r.get(key,r["retrieval"].get(key)) for r in valid]
            vals=[v for v in vals if v is not None]
            metrics[key]=({"mean":float(np.mean(vals)),"q05":float(np.quantile(vals,.05)),
                           "q95":float(np.quantile(vals,.95))} if vals else None)
        result[subset]=metrics
    return result


def evaluate(TX,TY,X,Y,terminal,tterminal):
    TD=TY-TX
    dtrue=Y-X
    report={"dimension":X.shape[1],"feature_collision_audit":collisions(X,Y,terminal,TX,TY,tterminal),
            "distance_audit":{"median_train_before_interpoint_sq":float(np.median(distance(TX,TX)[np.triu_indices(len(TX),1)])),
                              "mean_validation_delta_norm":float(np.linalg.norm(dtrue,axis=1).mean()),
                              "mean_train_delta_norm":float(np.linalg.norm(TD,axis=1).mean())},
            "controls":{"before_only_zero_delta":quality(np.zeros_like(X),X,Y,terminal),
                        "global_mean":quality(np.broadcast_to(TD.mean(axis=0),X.shape),X,Y,terminal)},
            "neighbors":{}}
    for k in KS:
        W,info=knn_weights(TX,X,k)
        prediction=W@TD
        result={"neighbor_audit":info,"local_field":quality(prediction,X,Y,terminal)}
        rng=np.random.default_rng(NULL_SEED+k)
        shuffled=[]
        random=[]
        for _ in range(NULL_DRAWS):
            D=TD[rng.permutation(len(TD))]
            shuffled.append(quality(W@D,X,Y,terminal))
            R=np.stack([TD[rng.choice(len(TD),size=k,replace=False)].mean(axis=0) for _ in X])
            random.append(quality(R,X,Y,terminal))
        result["shuffled_train_correspondence"]=null_summary(shuffled)
        result["random_train_direction"]=null_summary(random)
        report["neighbors"][str(k)]=result
    return report


def main():
    p=argparse.ArgumentParser()
    p.add_argument("folder")
    p.add_argument("--vectors-out")
    a=p.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    tr,trhash=load_rows(a.folder,"train",104)
    va,vahash=load_rows(a.folder,"validation",33)
    assert set(r[0] for r in tr).isdisjoint(r[0] for r in va)
    tt=np.array([r[-1] for r in tr],dtype=bool)
    vt=np.array([r[-1] for r in va],dtype=bool)
    report={"experiment":"fixed causal before-state directional retrieval; NO neural training, no Koopman, no path concatenation",
            "input_hashes":{"train":trhash,"validation":vahash},"training_examples":len(tr),
            "validation_examples":len(va),"terminal_train":int(tt.sum()),"terminal_validation":int(vt.sum()),
            "reserved_test_read":False,"ks":KS,"null_draws":NULL_DRAWS,"results":{}}
    vectors={"train_ids":np.array([r[0] for r in tr]),"validation_ids":np.array([r[0] for r in va]),
             "train_terminal":tt,"validation_terminal":vt}
    for name,seed in [("wl",None)]+[(f"frozen_gnn_{s}",s) for s in SEEDS]:
        all_before,all_after=features(tr+va,seed)
        TX,X=np.split(all_before,[len(tr)])
        TY,Y=np.split(all_after,[len(tr)])
        report["results"][name]=evaluate(TX,TY,X,Y,vt,tt)
        for key,value in (("train_before",TX),("train_after",TY),("validation_before",X),("validation_after",Y)):
            vectors[name+"_"+key]=value
    if a.vectors_out:
        np.savez_compressed(a.vectors_out,**vectors)
    print(json.dumps(report,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
