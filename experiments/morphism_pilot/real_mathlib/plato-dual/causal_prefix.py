import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import numpy as np
import torch
from continuity_geometry import chains
from fixed_geometry import features, load_rows, SEEDS
from edit_analogy import jsonl, weak_family, unit, weights

SEED=52031
HISTORIES=(1,2)
K=5

def examples(paths, records, history):
    by_id={r["id"]:r for r in records}
    items=[]
    for path in paths:
        for i in range(history,len(path)):
            prev=[by_id[e["id"]] for e in path[i-history:i]]
            cur=by_id[path[i]["id"]]
            if any(p["terminal"] for p in prev):
                continue
            items.append(({"id":cur["id"],"family":cur["family"],"module":cur["module"],
                  "theorem":cur["theorem"],"before":cur["index"],
                  "past":[p["index"] for p in prev],"pastLabel":prev[-1]["label"],
                  "nodes":cur["nodes"],"goals":cur["goals"],
                  "hashes":sorted({cur["beforeHash"]}|{p[k] for p in prev for k in ("beforeHash","afterHash")})},
                  {"label":cur["label"],"kind":cur["kind"],"terminal":cur["terminal"],"index":cur["index"]}))
    return items

def eligible(q,t):
    return (q["family"]!=t["family"] and q["theorem"]!=t["theorem"] and q["goals"]==t["goals"]
            and .5<=t["nodes"]/max(1,q["nodes"])<=2 and not set(q["hashes"])&set(t["hashes"]))

def distributions(labels,w):
    p=Counter()
    for a,b in zip(labels,w):
        p[a]+=float(b)
    return p

def rank_score(p,gold):
    g=p.get(gold,0)
    # Unseen classes are abstentions, not artificially placed atop ties.
    if g<=0: return [0.,0.,0.,0.]
    less=sum(v>g+1e-12 for v in p.values())
    ties=sum(abs(v-g)<=1e-12 for v in p.values())
    return [max(0,min(1,1-less))/ties,max(0,min(ties,3-less))/ties,
            float(np.mean(1/np.arange(less+1,less+ties+1))),float(g)]

def direction_score(p,truth):
    den=np.linalg.norm(p)*np.linalg.norm(truth)
    return float(p@truth/den) if den>1e-12 else 0.

def score_weights(query,contexts,tx,td,qx,qd):
    idx=np.array([x["before"] for x in contexts])
    prev=np.array([x["past"] for x in contexts])
    qs=qx[query["before"]]
    ds=np.sum((tx[idx]-qs)**2,axis=1)
    h=qd[query["past"]]
    dh=np.sum((unit(td[prev])-unit(h))**2,axis=2).mean(axis=1)
    return {"state":weights(ds,K),"history":weights(dh,K),"state_history":weights((ds+dh)/2,K),
            "reverse_history":weights((ds+np.sum((unit(td[prev][:,::-1])-unit(h))**2,axis=2).mean(axis=1))/2,K),
            "matched_random":np.ones(len(contexts))/len(contexts)}

def summarize(y,b,groups):
    if not y:return None
    y,b=np.array(y),np.array(b)
    g=defaultdict(list)
    for i,k in enumerate(groups):g[k].append(i)
    diff=np.array([(y[ix]-b[ix]).mean(axis=0) for ix in g.values()])
    macro=np.array([y[ix].mean(axis=0) for ix in g.values()])
    rng=np.random.default_rng(SEED)
    boot=diff[rng.integers(0,len(diff),size=(999,len(diff)))].mean(axis=1)
    return {"queries":len(y),"theorems":len(g),"micro":y.mean(axis=0).tolist(),
            "macro":macro.mean(axis=0).tolist(),"macro_delta_vs_state":diff.mean(axis=0).tolist(),
            "cluster_ci95_vs_state":np.quantile(boot,[.025,.975],axis=0).tolist() if len(g)>=5 else None}

def compare(train,validation,tx,ty,qx,qy):
    td=ty-tx; qd=qy-qx
    vals=defaultdict(list); groups=defaultdict(list); pool_sizes=[]; decisions=[]
    for q,out in validation:
        pool=[(t,o) for t,o in train if eligible(q,t)]
        if len(pool)<K:continue
        ctx=[t for t,o in pool]; outcomes=[o for t,o in pool]
        w=score_weights(q,ctx,tx,td,qx,qd)
        ix=[o["index"] for o in outcomes]
        labels=[o["label"] for o in outcomes]
        forecasts={m:(distributions(labels,ww),ww@td[ix]) for m,ww in w.items()}
        freq=distributions(labels,np.ones(len(labels))/len(labels))
        forecasts["matched_random"]=(dict((l,1/len(freq)) for l in freq),td[ix].mean(axis=0))
        forecasts["frequency"]=(freq,td[ix].mean(axis=0))
        forecasts["last_action"]=(dict([(q["pastLabel"],1.)]),qd[q["past"][-1]])
        forecasts["zero_motion"]=(freq,np.zeros(qd.shape[1]))
        # Predictions are complete before reading the held-out outcome.
        gold=out["label"]; truth=qd[out["index"]]
        pool_sizes.append(len(pool))
        decisions.append({"id":q["id"],"gold":gold,"terminal":out["terminal"],"pool":len(pool),
                          "top":{m:sorted(p,key=lambda l:(-p[l],l))[:3] for m,(p,_) in forecasts.items()}})
        for subset in ["all"]+([] if out["terminal"] else ["nonterminal"]):
            groups[subset].append(q["module"]+":"+q["theorem"])
            for m,(p,d) in forecasts.items():
                base=float(truth@truth)
                metric=rank_score(p,gold)+[direction_score(d,truth),float(np.sum((d-truth)**2)),base,
                                             float(np.linalg.norm(truth)>1e-12)]
                vals[subset,m].append(metric)
    return {"train":len(train),"validation":len(validation),"scored":len(pool_sizes),
            "pool_median":float(np.median(pool_sizes)) if pool_sizes else None,
            "metrics":{s:{m:summarize(v,vals[s,"state"],groups[s]) for (ss,m),v in vals.items() if ss==s} for s in groups},
            "decisions":decisions}

def load(raw,encoded,spec,split):
    paths=chains(raw,split)
    e={x["id"]:x for p in paths for x in p}
    rows,_=load_rows(encoded,"trace-"+split,len(e))
    graphs={g["id"]:g for g in jsonl(Path(encoded)/("trace-"+split+".jsonl"))}
    cohort={m["module"]:m for m in spec["modules"]}
    records=[]
    for i,(eid,_,_,terminal) in enumerate(rows):
        a=e[eid]; g=graphs[eid]["before"]
        assert cohort[a["module"]]["split"]==split
        records.append({"id":eid,"module":a["module"],"theorem":a["theorem"],"family":cohort[a["module"]]["family"],
                       "index":i,"kind":a["tacticKind"],"label":weak_family(a["tacticKind"]),"terminal":terminal,
                       "beforeHash":a["beforeGraphHash"],"afterHash":a["afterGraphHash"],"nodes":len(g["nodes"]),"goals":len(g["rootIds"])})
    return paths,records,rows

def main():
    p=argparse.ArgumentParser()
    for v in ("raw","encoded","cohort"):p.add_argument(v)
    a=p.parse_args();raw=Path(a.raw)
    spec=json.loads(Path(a.cohort).read_text())
    assert json.loads((raw/"audit.json").read_text())["cohort"]==spec
    ts,vs=[load(raw,a.encoded,spec,s) for s in ("train","validation")]
    assert {r["family"] for r in ts[1]}.isdisjoint(r["family"] for r in vs[1])
    assert {r["theorem"] for r in ts[1]}.isdisjoint(r["theorem"] for r in vs[1])
    torch.set_num_threads(1);torch.use_deterministic_algorithms(True)
    report={"experiment":"Exploratory causal prefix-only next-action and direction forecast, V4 family-separated frozen V3 prototype",
            "reserve_read":False,"metric_order":["weak_family_top1","weak_family_top3","weak_family_mrr","gold_mass","direction_cosine_zero_for_undefined","squared_error","zero_motion_squared_error","nonzero_truth"],
            "limits":"One observed action is not unique correct; no online proof search. Terminal status used only after prediction for reporting. Independent V4 sample, excluding two frozen extraction failures; no estimator tuning after V3 engineering smoke.","history":{}}
    vectors={s:(features(ts[2],s),features(vs[2],s)) for s in (None,*SEEDS)}
    for h in HISTORIES:
        report["history"][str(h)]={}
        tr=examples(ts[0],ts[1],h); va=examples(vs[0],vs[1],h)
        for seed in (None,*SEEDS):
            (tx,ty),(qx,qy)=vectors[seed]
            report["history"][str(h)]["wl" if seed is None else "gnn_"+str(seed)]=compare(tr,va,tx,ty,qx,qy)
    print(json.dumps(report,indent=2,allow_nan=False))

if __name__=="__main__": main()
