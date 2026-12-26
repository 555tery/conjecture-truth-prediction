import argparse
import collections
import hashlib
import itertools
import json
import math
from pathlib import Path
from rank import load, baseline_key, tier

KINDS=("exact","apply","rw","refine","intro","constructor","left","right","assumption","rfl","symm","contradiction","casesm","simp","apply_assumption","omega","solve_by_elim","other")
ORIGINS=("local","global","static","other")

def category(r):
    k=str(r.get("candidate_kind",r["action"])).strip().split(" ",1)[0]
    return k if k in KINDS else "other"

def encode(r):
    # Only candidate-conditioned structural quantities from pre-action Lean.
    # Declaration name, theorem/state identifiers, source paths and labels
    # are deliberately excluded. Category names use a fixed vocabulary.
    x=[1.]+[math.copysign(math.log1p(abs(float(v))),float(v)) for v in r["features"]]
    k=category(r)
    o=str(r.get("candidate_origin","static"))
    o=o if o in ORIGINS else "other"
    return x+[float(o==z) for z in ORIGINS]+[v if k==z else 0. for z in KINDS for v in x]

def pairs(groups,label):
    output=[]
    for state,rs in sorted(groups.items()):
        features={r["action"]:encode(r) for r in rs}
        ps=[]
        for a,b in itertools.combinations(sorted(rs,key=baseline_key),2):
            if tier(a)!=tier(b) or a[label]==b[label]:
                continue
            # Applicable-but-unclosed is a censored bounded observation,
            # not a mathematical negative (comparison only at the fixed cap).
            pos,neg=(a,b) if a[label]>b[label] else (b,a)
            key=hashlib.sha256((str(state)+"\x1f"+str(pos["action"])+"\x1f"+str(neg["action"])).encode()).digest()
            ps.append((key,[x-y for x,y in zip(features[pos["action"]],features[neg["action"]])]))
        if ps:
            output.append([v for _,v in sorted(ps,key=lambda z:z[0])[:512]])
    return output

def fit(groups,label):
    n=len(encode(next(iter(groups.values()))[0]))
    p=pairs(groups,label)
    w=[0.]*n
    for _ in range(80):
        g=[.002*v for v in w]
        for ps in p:
            weight=1/(len(p)*len(ps))
            for delta in ps:
                z=sum(x*y for x,y in zip(w,delta))
                grad=weight/(1+math.exp(max(-40,min(40,z))))
                for j,v in enumerate(delta):
                    g[j]-=grad*v
        w=[x-.08*y for x,y in zip(w,g)]
    return w,p

def evaluation(groups,w):
    out={}
    for state,rs in groups.items():
        symbol=sorted(rs,key=baseline_key)
        scores={r["action"]:sum(x*y for x,y in zip(w,encode(r))) for r in rs}
        learned=sorted(rs,key=lambda r:(-r["priority"],-r.get("exact_match",0),-scores[r["action"]],r.get("bank_index",0),r["action"]))
        assert [tier(r) for r in symbol]==[tier(r) for r in learned]
        assert len({r.get("generation_hb",0) for r in rs})==1
        gen=rs[0].get("generation_hb",0)
        group=out.setdefault(rs[0]["family"],{"states":0,"candidates":0,"generation_hb":0,"baseline":collections.Counter(),"learned":collections.Counter()})
        group["states"]+=1
        group["candidates"]+=len(rs)
        group["generation_hb"]+=gen
        score_counts=collections.Counter(tier(r) for r in rs)
        group["states_with_ties"]=group.get("states_with_ties",0)+int(any(n>1 for n in score_counts.values()))
        group["states_with_informative_bounded_tie"]=group.get("states_with_informative_bounded_tie",0)+int(any(a["bounded"]!=b["bounded"] and tier(a)==tier(b) for a,b in itertools.combinations(rs,2)))
        for label,seq in (("baseline",symbol),("learned",learned)):
            length=next((i for i,r in enumerate(seq,1) if r["bounded"]),len(seq))
            group[label].update(dict(attempts=length, first_applicable=seq[0]["applicable"], first_bounded=seq[0]["bounded"], witness_in_pool=int(any(r["bounded"] for r in seq)), offline_hb=sum(r["cost"] for r in seq[:length])+gen))
            for cap in (8,16,32,64):
                upto=min(cap,length)
                group[label].update({f"witness_at_{cap}":int(any(r["bounded"] for r in seq[:cap])), f"attempts_at_{cap}":upto, f"offline_hb_at_{cap}":sum(r["cost"] for r in seq[:upto])+gen})
            if all("direct" in r for r in seq):
                direct_length=next((i for i,r in enumerate(seq,1) if r["direct"]),len(seq))
                group[label].update(dict(direct_witness_in_pool=int(any(r["direct"] for r in seq)),direct_attempts=direct_length,direct_cost=sum(r.get("direct_cost",r["cost"]) for r in seq[:direct_length])+gen))
    return out

def run(groups):
    split={s:{k:v for k,v in groups.items() if v[0]["split"]==s} for s in ("train","valid","test")}
    if not split["train"] or not split["test"]:
        raise ValueError("need train/test")
    out={"scope":"fixed-pool offline first-witness schedule evaluation only (not online proof search)", "features":"anonymized structural goal/context and candidate features; fixed action category and origin; no declaration IDs", "splits":{}}
    for s,g in split.items():
        out["splits"][s]={"states":len(g),"actions":sum(map(len,g.values())),"bounded":sum(r["bounded"] for rs in g.values() for r in rs),"applicable":sum(r["applicable"] for rs in g.values() for r in rs),"families":sorted({rs[0]["family"] for rs in g.values()}),"typed_rows":sum("candidate_kind" in r for rs in g.values() for r in rs)}
    for label in ("applicable","bounded"):
        w,p=fit(split["train"],label)
        out[label]={"train_pairs":sum(map(len,p)),"train_informative_states":len(p),"weights":w,"test":evaluation(split["test"],w)}
    return out

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("rows",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    result=run(load(args.rows))
    result["source_sha256"]=hashlib.sha256(args.rows.read_bytes()).hexdigest()
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:({a:b for a,b in v.items() if a!="weights"} if isinstance(v,dict) else v) for k,v in result.items()}))
