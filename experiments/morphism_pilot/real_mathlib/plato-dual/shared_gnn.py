import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import sys

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "graph-v2"))
from obligation_graph_model import ObligationRanker, batch, tensorize

SEEDS = (17, 41, 73)
BUCKETS = 128
ROUNDS = 2
WIDTH = 48
LAYERS = 4
LATENT = 64
EPOCHS = 16
BATCH = 16
TAU = 0.15


def stable(x):
    return hashlib.blake2b(json.dumps(x, sort_keys=True, separators=(",", ":")).encode(),
                          digest_size=16).hexdigest()


def unit(x):
    return x / np.maximum(np.linalg.norm(x, axis=-1, keepdims=True), 1e-12)


def wl(g):
    assert g["schema"] == "lean-obligation-initial-state-v2"
    nodes = g["nodes"]
    adj = [[] for _ in nodes]
    for edge in g["edges"]:
        a, b, k = edge["a"], edge["b"], [edge["kind"], edge.get("index")]
        adj[a].append(("out", k, b))
        adj[b].append(("in", k, a))
    labels = [stable(n) for n in nodes]
    result = []
    for i in range(ROUNDS + 1):
        h = np.zeros(BUCKETS, dtype=np.float32)
        for label in labels:
            h[int(label[:16], 16) % BUCKETS] += 1
        result.append(unit(np.sqrt(h)))
        if i != ROUNDS:
            labels = [stable([v, sorted((d, stable(k), labels[j]) for d, k, j in adj[i])])
                      for i, v in enumerate(labels)]
    return np.concatenate(result) / math.sqrt(ROUNDS + 1)


def from_static(g):
    assert g["schema"] == "lean-expr-dag-v1" and not g["definitionValues"]
    assert len(g["roots"]) == 1
    raw, syms = g["nodes"], g["symbols"]
    n = len(raw)
    nodes = [{"tag": "obligationState", "role": "shared"}]
    edges = []
    def e(a,b,k,index=None):
        edges.append(dict(a=a,b=b,kind=k,**({} if index is None else {"index":index})))
    for i, row in enumerate(raw, 1):
        t, *a = row
        x = {"tag":t, "role":"shared"}
        def expr(j,k,index=None):
            assert 0 <= j < n
            e(i,j+1,k,index)
        def sym(j,k):
            assert 0 <= j < len(syms)
            e(i,n+1+j,k)
        if t in ("levelParam","bvar"):
            x["index"]=a[0]
        elif t=="nat":
            x["value"]=str(a[0])
        elif t=="string":
            x["tag"]="anonymousString"
            x["redacted"]=True
        elif t=="levelZero":
            pass
        elif t=="sort":
            expr(a[0],"sortLevel")
        elif t=="levelSucc":
            expr(a[0],"universeArgument",0)
        elif t in ("levelMax","levelIMax"):
            expr(a[0],"universeArgument",0)
            expr(a[1],"universeArgument",1)
        elif t=="app":
            expr(a[0],"function")
            expr(a[1],"argument")
        elif t in ("lam","forall"):
            x["binderInfo"]=a[0]
            expr(a[1],"binderType")
            expr(a[2],"body")
        elif t=="let":
            x["nondep"]=bool(a[0])
            expr(a[1],"binderType")
            expr(a[2],"letValue")
            expr(a[3],"body")
        elif t=="const":
            sym(a[0],"constantRef")
            for j, l in enumerate(a[1]):
                expr(l,"constUniverse",j)
        elif t=="proj":
            sym(a[0],"projectionDecl")
            x["index"]=a[1]
            expr(a[2],"projectionObject")
        else:
            raise ValueError(t)
        nodes.append(x)
    for j,s in enumerate(syms):
        assert s["value"] is None
        nodes.append({"tag":"declaration","role":"shared","kind":s["kind"],
                      "depth":s["depth"],"universeArity":s["universeArity"]})
        if s["type"] is not None:
            assert 0<=s["type"]<n
            e(n+1+j,s["type"]+1,"declarationType")
    root=syms[g["roots"][0]]
    assert root["kind"]=="theorem" and root["type"] is not None
    nodes.append({"tag":"expressionRoot","role":"goal","position":0})
    e(0,len(nodes)-1,"goalRoot",0)
    e(len(nodes)-1,root["type"]+1,"rootExpr")
    e(0,n+1+g["roots"][0],"declarationType")
    return {"schema":"lean-obligation-initial-state-v2","nodes":nodes,"edges":edges,
            "root":0,"rootIds":[len(nodes)-1]}


def mk_graph(g):
    assert g["schema"] == "lean-obligation-initial-state-v2"
    assert not any(n.get("role")=="candidate" for n in g["nodes"])
    return (tensorize(g), wl(g))


def jsonlines(path):
    with Path(path).open() as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def static_data(graphs,pairs):
    mp=json.loads(Path(pairs).read_text())
    seen=set()
    assert len({p["pairId"] for p in mp})==len(mp)
    ids=[p[k] for p in mp for k in ("sourceId","targetId")]
    assert len(ids)==len(set(ids))
    keep=[p for p in mp if p["split"] in ("train","validation")]
    needed={p[k] for p in keep for k in ("sourceId","targetId")}
    records={}
    for r in jsonlines(graphs):
        assert r["id"] not in seen
        seen.add(r["id"])
        if r["id"] in needed:
            records[r["id"]]=mk_graph(from_static(r["graph"]))
    assert seen==set(ids) and set(records)==needed
    return [dict(pair=p["pairId"],split=p["split"],family=p["family"],module=p["module"],
                 kind="static_type", a=[records[p["sourceId"]]], b=[records[p["targetId"]]],
                 terminal=False) for p in sorted(keep,key=lambda p:p["pairId"])]


def dynamic_data(path, manifest, side_a, side_b):
    meta={}
    if manifest:
        for p in json.loads(Path(manifest).read_text()):
            assert p["pair"] not in meta
            meta[p["pair"]]=p
    rows={}
    seen={}
    for r in jsonlines(path):
        p=r["pair"]
        m=meta.get(p,r)
        split,family,module=[m[k] for k in ("split","family","module")]
        if p in seen:
            assert seen[p]==(split,family,module)
        seen[p]=(split,family,module)
        assert split in ("train","validation","test","reserve")
        if split not in ("train","validation"):
            continue
        side=r["side"]
        assert side in (side_a,side_b)
        key=(p,int(r["step"]),side)
        assert key not in rows
        assert r["before"]["rootIds"], "transition from no goals"
        rows[key]=(r["actionKind"],[mk_graph(r["before"]),mk_graph(r["after"])],
                   not r["after"]["rootIds"])
    out=[]
    for p, step in sorted({(p,step) for p,step,_ in rows}):
        x,y=rows[p,step,side_a],rows[p,step,side_b]
        split,family,module=seen[p]
        out.append(dict(pair=p,split=split,family=family,module=module,
                        kind=x[0] if x[0]==y[0] else "mismatch",
                        a=x[1],b=y[1],terminal=x[2] or y[2]))
    return out


def check_splits(rows):
    tr=[r for r in rows if r["split"]=="train"]
    va=[r for r in rows if r["split"]=="validation"]
    assert len(tr)>1 and len(va)>1
    for key in ("pair","module","family"):
        disjoint={r[key] for r in tr}.isdisjoint({r[key] for r in va})
        assert disjoint, f"split leak: {key}"
    return tr,va


class Encoder(nn.Module):
    def __init__(self):
        super().__init__()
        self.gnn=ObligationRanker(width=WIDTH,layers=LAYERS,with_context=False)
        self.proj=nn.Sequential(nn.Linear(8*WIDTH+4,LATENT),nn.LayerNorm(LATENT))
        self.decode=nn.Linear(LATENT,BUCKETS*(ROUNDS+1))

    def forward(self,graphs):
        b=batch([g[0] for g in graphs])
        z=F.normalize(self.proj(self.gnn.embedding(b)),dim=-1)
        h=F.normalize(F.softplus(self.decode(z)),dim=-1)
        return z,h


def encode(model,rows,train=False):
    t=len(rows[0]["a"])
    graphs=[g for r in rows for k in ("a","b") for g in r[k]]
    z,h=model(graphs)
    truth=torch.from_numpy(np.stack([g[1] for g in graphs]))
    rec=(1-(h*truth).sum(-1)).mean()
    z=z.reshape(len(rows),2,t,LATENT)
    return z,rec


def signature(r,k):
    return tuple(stable(g[1].tolist()) for g in r[k])


def contrast(X,Y,mask):
    a=F.normalize(X,dim=1)
    b=F.normalize(Y,dim=1)
    l=a@b.T/TAU
    def directional(score,positive):
        return (torch.logsumexp(score,1)-torch.logsumexp(score.masked_fill(~positive,-torch.inf),1)).mean()
    return (directional(l,mask)+directional(l.T,mask.T))/2


def transition(z):
    return z[:,:,0] if z.shape[2]==1 else z[:,:,1]-z[:,:,0]


def shuffle_indices(train,rng):
    groups=collections.defaultdict(list)
    for i,r in enumerate(train):
        groups[r["kind"]].append(i)
    perm=np.arange(len(train))
    for ids in groups.values():
        ids=rng.permutation(ids)
        perm[ids]=np.roll(ids,1)
    return perm


def train_model(train,seed,mode):
    torch.manual_seed(seed)
    rng=np.random.default_rng(seed)
    model=Encoder()
    if mode=="frozen_random":
        return model,{"epochs":0}
    opt=torch.optim.AdamW(model.parameters(),lr=0.001,weight_decay=0.0001)
    rec_log=[]
    alignment_log=[]
    perm=shuffle_indices(train,rng) if mode=="shuffled_correspondence" else np.arange(len(train))
    changed=sum(int(signature(train[i],"b")!=signature(train[j],"b"))
                for i,j in enumerate(perm))
    if mode=="shuffled_correspondence" and changed==0:
        return None,{"reason":"no distinct within-action shuffled correspondence"}
    rng=np.random.default_rng(seed)
    for _ in range(EPOCHS):
        order=rng.permutation(len(train))
        for l in range(0,len(order),BATCH):
            ids=order[l:l+BATCH]
            samples=[train[i] for i in ids]
            align_samples=[dict(train[i],b=train[j]["b"]) for i,j in zip(ids,perm[ids])]
            z,rec=encode(model,samples)
            loss=rec
            con=None
            if mode in ("aligned","shuffled_correspondence") and len(samples)>1:
                zz=z if mode=="aligned" else encode(model,align_samples)[0]
                D=transition(zz)
                sa=[signature(r,"a") for r in align_samples]
                sb=[signature(r,"b") for r in align_samples]
                mask=torch.tensor([[sa[i]==sa[j] or sb[i]==sb[j] for j in range(len(sa))]
                                   for i in range(len(sa))],dtype=torch.bool)
                con=contrast(D[:,0],D[:,1],mask)
                loss=rec+0.25*con
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()
            rec_log.append(float(rec.detach()))
            if con is not None:
                alignment_log.append(float(con.detach()))
    return model,{"epochs":EPOCHS,"steps":len(rec_log),
                  "initial_reconstruction":rec_log[0],"final_reconstruction":rec_log[-1],
                  "final_alignment":alignment_log[-1] if alignment_log else None,
                  "changed_shuffled_anchors":changed}


def evaluate_embeddings(model,rows):
    if model is None:
        z=np.stack([[[g[1] for g in r[k]] for k in ("a","b")] for r in rows])
        return z,None
    with torch.no_grad():
        model.eval()
        zs,rs=[],[]
        for j in range(0,len(rows),BATCH):
            rr=rows[j:j+BATCH]
            z,rec=encode(model,rr)
            zs.append(z.cpu().numpy())
            rs.append(float(rec)*len(rr))
    return np.concatenate(zs),sum(rs)/len(rows)


def scores(A,B,rows,subset,pool_key):
    values=[]
    for X,Y in ((A,B),(B,A)):
        for i in subset:
            pool=[j for j in range(len(rows)) if pool_key is None or
                  rows[i][pool_key]==rows[j][pool_key]]
            if len(pool)<2:
                continue
            dist=np.sum((Y[pool]-X[i])**2,axis=1,dtype=np.float64)
            gold=dist[pool.index(i)]
            tol=1e-6*max(1.,abs(gold))
            less=int((dist<gold-tol).sum())
            equal=int((abs(dist-gold)<=tol).sum())
            values.append((1/len(pool), max(0,min(1-less,equal))/equal,
                           max(0,min(3-less,equal))/equal,
                           sum(1/k for k in range(less+1,less+equal+1))/equal,
                           float(equal>1)))
    if not values:
        return {"queries":0}
    v=np.mean(values,axis=0)
    return dict(zip(("chance_top1","top1","top3","mrr","tied_gold"),v),
                queries=len(values))


def metrics(z,rows):
    before=z[:,:,0]
    dyn=z.shape[2]==2
    delta=z[:,:,1]-before if dyn else before
    variants={"delta" if dyn else "static":delta}
    if dyn:
        variants["before_only"]=before
        variants["joint"]=np.concatenate((before,z[:,:,1],delta),axis=-1)/math.sqrt(3)
    allids=list(range(len(rows)))
    wl_changed=[i for i,r in enumerate(rows) if signature(r,"a")!=signature(r,"b")]
    nonterminal=[i for i,r in enumerate(rows) if not r["terminal"]]
    subsets={"all":allids,"structurally_changed":wl_changed}
    if dyn:
        subsets["nonterminal"]=nonterminal
    result={}
    for name,M in variants.items():
        result[name]={s:{pk or "global":scores(M[:,0],M[:,1],rows,inds,pk)
                         for pk in (None,"family","module","kind")}
                      for s,inds in subsets.items()}
    result["mean_pair_distance"]=float(np.mean(np.sum((delta[:,0]-delta[:,1])**2,axis=1)))
    result["zero_delta_sides"]=int((np.linalg.norm(delta,axis=-1)<1e-8).sum()) if dyn else None
    result["structurally_changed_count"]=len(wl_changed)
    return result


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--graphs")
    p.add_argument("--pairs")
    p.add_argument("--transitions")
    p.add_argument("--manifest")
    p.add_argument("--side-a",default="source")
    p.add_argument("--side-b",default="target")
    a=p.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    assert bool(a.transitions)!=bool(a.graphs and a.pairs)
    rows=(dynamic_data(a.transitions,a.manifest,a.side_a,a.side_b) if a.transitions
          else static_data(a.graphs,a.pairs))
    tr,va=check_splits(rows)
    report={"experiment":"real proof-state paired transitions" if a.transitions else
            "real theorem-type static sanity; no proof states or proof acceleration",
            "n_train":len(tr),"n_validation":len(va),"seeds":SEEDS,
            "train_families":sorted({r["family"] for r in tr}),
            "validation_families":sorted({r["family"] for r in va}),
            "train_modules":len({r["module"] for r in tr}),
            "validation_modules":len({r["module"] for r in va}),
            "cross_split_wl_signature_overlap":len({signature(r,k) for r in tr for k in ("a","b")} &
                {signature(r,k) for r in va for k in ("a","b")}),
            "terminal_pairs_validation":sum(r["terminal"] for r in va),
            "test_features_not_used_in_this_run":True,"input_hashes":{k:hashlib.sha256(Path(v).read_bytes()).hexdigest() for k,v in vars(a).items() if k in ("graphs","pairs","transitions","manifest") and v},"results":{}}
    z,_=evaluate_embeddings(None,va)
    report["results"]["wl"]=metrics(z,va)
    for mode in ("frozen_random","reconstruction_only","aligned","shuffled_correspondence"):
        results=[]
        for seed in SEEDS:
            model,log=train_model(tr,seed,mode)
            if model is None:
                results.append({"seed":seed,"training":log})
                continue
            z,err=evaluate_embeddings(model,va)
            results.append({"seed":seed,"training":log,"validation_reconstruction_error":err,
                            "retrieval":metrics(z,va)})
        report["results"][mode]=results
    print(json.dumps(report,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
