import argparse, hashlib, json, math
from pathlib import Path
import numpy as np

WIDTH = 256
ROUNDS = 2
CAP_DIM = 8
N_SHUFFLES = 99
SEED = 73191

def digest(x):
    return hashlib.blake2b(json.dumps(x, separators=(",", ":"), sort_keys=True).encode(), digest_size=16).hexdigest()

def feature(g):
    assert g["schema"] == "lean-expr-dag-v1" and g["definitionValues"] is False
    assert set(g) == {"schema", "definitionValues", "maxDepth", "roots", "symbols", "nodes"}
    assert len(g["roots"]) == 1
    n = len(g["nodes"])
    syms = g["symbols"]
    adj = [[] for _ in range(n + len(syms))]
    labels = []
    def edge(i,j,role):
        assert 0 <= i < len(adj) and 0 <= j < len(adj)
        adj[i].append(("out",role,j))
        adj[j].append(("in",role,i))
    for i,row in enumerate(g["nodes"]):
        tag,*a = row
        base = ["expr",tag]
        def e(j,role): 
            assert 0 <= j < n
            edge(i,j,role)
        if tag in ("levelParam","bvar"): base.append(a[0])
        elif tag == "nat": base.append(str(a[0]))
        elif tag in ("levelZero","string"): pass
        elif tag in ("levelSucc","sort"): e(a[0],"child")
        elif tag in ("levelMax","levelIMax","app"):
            e(a[0],"left")
            e(a[1],"right")
        elif tag in ("lam","forall"):
            base.append(a[0])
            e(a[1],"type")
            e(a[2],"body")
        elif tag == "let":
            base.append(a[0])
            e(a[1],"type")
            e(a[2],"value")
            e(a[3],"body")
        elif tag == "const":
            assert 0 <= a[0] < len(syms)
            edge(i,n+a[0],"constant")
            for j,l in enumerate(a[1]): e(l,f"universe{j}")
        elif tag == "proj":
            assert 0 <= a[0] < len(syms)
            edge(i,n+a[0],"projection")
            base.append(a[1])
            e(a[2],"subject")
        else: raise ValueError(f"Unsupported node tag {tag}")
        labels.append(digest(base))
    for j,s in enumerate(syms):
        assert set(s) == {"type","value","depth","kind","universeArity"} and s["value"] is None
        root = j in g["roots"]
        if root: assert s["kind"] == "theorem" and s["type"] is not None
        labels.append(digest(["symbol",root,s["depth"],s["kind"],s["universeArity"],s["type"] is not None]))
        if s["type"] is not None:
            assert 0 <= s["type"] < n
            edge(n+j,s["type"],"declaration-type")
    result=[]
    for r in range(ROUNDS+1):
        h=np.zeros(WIDTH)
        for label in labels: h[int(label[:16],16)%WIDTH]+=1
        h=np.sqrt(h)
        result.append(h/max(np.linalg.norm(h),1e-15))
        if r < ROUNDS:
            labels=[digest([v,sorted((direction,role,labels[j]) for direction,role,j in adj[i])]) for i,v in enumerate(labels)]
    return np.concatenate(result)/math.sqrt(ROUNDS+1)

def load_records(path,pairs_path,split):
    pairs=json.loads(Path(pairs_path).read_text())
    assert isinstance(pairs,list) and pairs
    pairs=sorted(pairs,key=lambda p:p["pairId"])
    ids = [p[k] for p in pairs for k in ("sourceId","targetId")]
    assert len(ids)==len(set(ids)) and len({p["pairId"] for p in pairs})==len(pairs)
    assert all(p["split"] in ("train","validation","test") for p in pairs)
    needed={p[k] for p in pairs if p["split"] in ("train",split) for k in ("sourceId","targetId")}
    records={};seen=set()
    for line in Path(path).read_text().splitlines():
        if not line.strip(): continue
        row=json.loads(line)
        assert set(row)=={"id","graph"} and row["id"] not in seen
        seen.add(row["id"])
        if row["id"] in needed: records[row["id"]] = feature(row["graph"])
    assert seen==set(ids) and set(records)==needed, "Missing or extra theorem graph records"
    return records,pairs

def embed_pairs(records,pairs):
    X=np.vstack([records[p["sourceId"]] for p in pairs])
    Y=np.vstack([records[p["targetId"]] for p in pairs])
    return X,Y

def fit_pca(X,Y):
    M=np.vstack((X,Y))
    mu=M.mean(axis=0)
    _,s,vh=np.linalg.svd(M-mu,full_matrices=False)
    rank=int(np.sum(s > max(1e-12,1e-10*s[0])))
    d=min(CAP_DIM,len(X)-1,rank)
    if d<1: raise ValueError("No usable train-only PCA direction(s)")
    return mu,vh[:d].T,rank

def procrustes(X,Y):
    mx,my=X.mean(0),Y.mean(0)
    C=(X-mx).T@(Y-my)
    U,s,Vt=np.linalg.svd(C,full_matrices=False)
    return mx,my,U@Vt,s

def expected_rank_metrics(pred,truth,pairs,pool):
    hits=[]; ambiguous=[]; sizes=[]
    for i,p in enumerate(pairs):
        eligible=np.array([j for j,q in enumerate(pairs)
          if pool=="global" or p[pool]==q[pool]],dtype=int)
        if len(eligible)<2: continue
        assert i in eligible
        ds=np.sum((truth[eligible]-pred[i])**2,axis=1)
        d0=float(ds[np.where(eligible==i)[0][0]])
        tol=1e-10*max(1.0,abs(d0))
        better=int(np.sum(ds<d0-tol))
        ties=int(np.sum(np.abs(ds-d0)<=tol))
        assert ties>0
        hits.append([max(0,min(k-better,ties))/ties for k in (1,3,5)]+[
          sum(1/r for r in range(better+1,better+ties+1))/ties])
        ambiguous.append(ties>1)
        sizes.append(len(eligible))
    if not hits: return {"queries":0}
    a=np.array(hits)
    return {"queries":len(a),"top1":float(a[:,0].mean()),"top3":float(a[:,1].mean()),
            "top5":float(a[:,2].mean()),"mrr":float(a[:,3].mean()),
            "ambiguous_gold_rank":float(np.mean(ambiguous)),
            "pool_size_min":int(min(sizes)),"pool_size_median":float(np.median(sizes)),
            "chance_top1":float(np.mean(1/np.array(sizes)))}

def evaluate(records,pairs,split):
    train=[p for p in pairs if p["split"]=="train"]
    test=[p for p in pairs if p["split"]==split]
    assert len(train)>=2 and len(test)>=2
    X,Y=embed_pairs(records,train)
    rawA,rawB=embed_pairs(records,test)
    mu,V,rank=fit_pca(X,Y)
    X,Y,A,B=[(z-mu)@V for z in (X,Y,rawA,rawB)]
    mx,my,R,s=procrustes(X,Y)
    def both(pred_ab,pred_ba,truth_ab,truth_ba):
        return {p:{"a_to_b":expected_rank_metrics(pred_ab,truth_ab,test,p),
                  "b_to_a":expected_rank_metrics(pred_ba,truth_ba,test,p)}
                 for p in ("global","family","module")}
    out={"identity_raw":both(rawA,rawB,rawB,rawA),
         "identity_pca":both(A,B,B,A),
         "centroid_translation":both(A-mx+my,B-my+mx,B,A),
         "procrustes":both((A-mx)@R+my,(B-my)@R.T+mx,B,A)}
    def avg_mrr(metric):
        return float(np.mean([metric[k]["mrr"] for k in ("a_to_b","b_to_a")]))
    observed=avg_mrr(out["procrustes"]["global"])
    rng=np.random.default_rng(SEED)
    null={}
    for mode in ("global","within_family"):
        scores=[]
        for j in range(N_SHUFFLES):
            if mode=="global": perm=rng.permutation(len(train))
            else:
                perm=np.arange(len(train))
                for family in sorted({p["family"] for p in train}):
                    indices=np.array([i for i,p in enumerate(train) if p["family"]==family])
                    perm[indices]=rng.permutation(indices)
            mx0,my0,R0,_=procrustes(X,Y[perm])
            score=np.mean([expected_rank_metrics((A-mx0)@R0+my0,B,test,"global")["mrr"],
                           expected_rank_metrics((B-my0)@R0.T+mx0,A,test,"global")["mrr"]])
            scores.append(float(score))
        null[mode]={"draws":N_SHUFFLES,"mean_global_mrr":float(np.mean(scores)),
          "p95_global_mrr":float(np.quantile(scores,.95)),
          "fraction_ge_observed_plus_one":(1+sum(x>=observed-1e-12 for x in scores))/(N_SHUFFLES+1)}
    train_features={tuple(v) for v in np.vstack(embed_pairs(records,train))}
    overlaps=sum(tuple(v) in train_features for v in np.vstack((rawA,rawB)))
    return {"split":split,"train_pairs":len(train),"evaluation_pairs":len(test),
        "train_modules":len({p["module"] for p in train}),"evaluation_modules":len({p["module"] for p in test}),
        "shared_modules":len({p["module"] for p in train}&{p["module"] for p in test}),
        "cross_split_identical_feature_vectors":overlaps,
        "pca_rank":rank,"dimension":len(mx),"cross_cov_rank":int(np.sum(s>max(1e-12,1e-10*s[0]))),
        "train_singular_values":s.tolist(),
        "raw_identical_pair_fraction":float(np.mean(np.linalg.norm(rawA-rawB,axis=1)<1e-12)),
        "mean_squared_error_pca_identity":float(np.mean(np.sum((A-B)**2,axis=1))),
        "mean_squared_error_pca_procrustes":float(np.mean(np.sum(((A-mx)@R+my-B)**2,axis=1))),
        "metrics":out,"shuffled_anchor_controls":null,
        "note":"Expected tie-aware hits and MRR; same-module/family pools conditional on known group, singletons excluded. Fixed global MRR is exploratory and proof-free."}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--graphs", required=True)
    p.add_argument("--pairs", required=True)
    p.add_argument("--split",choices=["validation","test"],default="validation")
    args=p.parse_args()
    records,pairs=load_records(args.graphs,args.pairs,args.split)
    report=evaluate(records,pairs,args.split)
    report["graphs_sha256"]=hashlib.sha256(Path(args.graphs).read_bytes()).hexdigest()
    report["pairs_sha256"]=hashlib.sha256(Path(args.pairs).read_bytes()).hexdigest()
    print(json.dumps(report,indent=2,sort_keys=True,allow_nan=False))

if __name__=="__main__":
    main()
