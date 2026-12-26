import argparse
import collections
import hashlib
import itertools
import json
import math
import random
from pathlib import Path

def load(path):
    rows = [json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()]
    return validate(rows)

def validate(rows):
    groups = collections.defaultdict(list)
    theorem_splits = collections.defaultdict(set)
    family_splits = collections.defaultdict(set)
    dim = None
    for raw in rows:
        r=dict(raw)
        if r.get('split')=='validation':
            r['split']='valid'
        for k in ("state_id","theorem_id","family","split","action","priority","features","applicable","bounded","cost","censored"):
            if k not in r:
                raise ValueError(f"missing {k}")
        if r["split"] not in ("train","valid","test"):
            raise ValueError("invalid split")
        if r["bounded"] not in (0,1) or r["applicable"] not in (0,1) or r["censored"] not in (0,1):
            raise ValueError("invalid label")
        if r["bounded"] and (not r["applicable"] or r["censored"]):
            raise ValueError("inconsistent positive label")
        if r["applicable"] and not r["bounded"] and not r["censored"]:
            raise ValueError("unclosed applicable action must be marked censored")
        if not isinstance(r["cost"], (float,int)) or not math.isfinite(r["cost"]) or r["cost"] < 0:
            raise ValueError("invalid cost")
        if dim is None:
            dim = len(r["features"])
        if not dim or len(r["features"]) != dim or not all(isinstance(x,(int,float)) and math.isfinite(x) for x in r["features"]):
            raise ValueError("invalid features")
        theorem_splits[r["theorem_id"]].add(r["split"])
        family_splits[r["family"]].add(r["split"])
        groups[r["state_id"]].append(r)
    if not groups or any(len(s)>1 for s in (*theorem_splits.values(),*family_splits.values())):
        raise ValueError("empty data or grouped split leakage")
    for rs in groups.values():
        for field in ("theorem_id","family","split"):
            if len({r[field] for r in rs}) != 1:
                raise ValueError("nonuniform state metadata")
        if len({r["action"] for r in rs}) != len(rs):
            raise ValueError("duplicate action")
    return dict(groups)

def tier(r):
    return (r["priority"], r.get("exact_match",0))

def baseline_key(r):
    return (-r["priority"],-r.get("exact_match",0),r.get("bank_index",0),r["action"])

def feature(r,vocab):
    x=[1.]+[float(x) for x in r["features"]]
    key=str(r["action"])
    return x+list(itertools.chain.from_iterable(x if key==a else [0.]*len(x) for a in vocab))

def make_pairs(groups,label,vocab):
    out=[]
    for rs in groups.values():
        pairs = []
        for a,b in itertools.combinations(sorted(rs,key=baseline_key),2):
            if tier(a) != tier(b) or a[label] == b[label]:
                continue
            sign=1 if a[label]>b[label] else -1
            pairs.append([sign*(x-y) for x,y in zip(feature(a,vocab),feature(b,vocab))])
        if pairs:
            out.append(pairs)
    return out

def fit(groups,label,epochs=100,rate=.1,l2=.001):
    vocab=sorted({str(r['action']) for rs in groups.values() for r in rs})
    pairs=make_pairs(groups,label,vocab)
    n=(len(next(iter(groups.values()))[0]['features'])+1)*(1+len(vocab))
    w=[0.]*n
    for _ in range(epochs):
        g=[l2*x for x in w]
        for ps in pairs:
            weight=1/(len(ps)*len(pairs))
            for delta in ps:
                z=sum(a*b for a,b in zip(w,delta))
                loss_grad=1/(1+math.exp(max(-40,min(40,z))))
                for j,d in enumerate(delta):
                    g[j]-=weight*loss_grad*d
        w=[v-rate*d for v,d in zip(w,g)]
    return {"weights":w,"vocab":vocab},pairs

def score(r,model):
    return sum(x*y for x,y in zip(feature(r,model['vocab']),model['weights']))

def evaluate(groups,w):
    by_family=collections.defaultdict(list)
    for state,rs in groups.items():
        symbol=sorted(rs,key=baseline_key)
        learned=sorted(rs,key=lambda r:(-r["priority"],-r.get("exact_match",0),-score(r,w),r.get("bank_index",0),r["action"]))
        assert [tier(r) for r in symbol]==[tier(r) for r in learned]
        def measures(seq):
            order=next((i for i,r in enumerate(seq,1) if r["bounded"]),len(seq))
            return {"tested_to_first_witness_or_end":order,"first_action_applicable":seq[0]["applicable"],"first_action_bounded":seq[0]["bounded"],"bounded_witness_in_bank":any(r["bounded"] for r in seq),"offline_cost_to_witness_or_end":sum(r["cost"] for r in seq[:order])}
        by_family[rs[0]["family"]].append({"state":state,"baseline":measures(symbol),"learned":measures(learned)})
    return dict(by_family)

def aggregate(metrics):
    out={}
    for fam,rs in metrics.items():
        result={"states":len(rs)}
        for m in ("baseline","learned"):
            result[m]={k:sum(r[m][k] for r in rs) for k in rs[0][m]}
        out[fam]=result
    return out

def run(groups):
    split={s:{k:v for k,v in groups.items() if v[0]["split"]==s} for s in ("train","valid","test")}
    if not split["train"] or not split["test"]:
        raise ValueError("need train and test groups")
    out={"scope":"offline counterfactual scheduling only, not end-to-end search claims","splits":{s:{"states":len(g),"actions":sum(len(v) for v in g.values()),"applicable":sum(r["applicable"] for v in g.values() for r in v),"bounded":sum(r["bounded"] for v in g.values() for r in v),"families":sorted({v[0]["family"] for v in g.values()})} for s,g in split.items()}}
    for label in ("applicable","bounded"):
        w,pairs=fit(split["train"],label)
        out[label]={"model":w,"informative_training_states":len(pairs),"pairs":sum(map(len,pairs)),"test_by_family":aggregate(evaluate(split["test"],w))}
    return out

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("rows")
    p.add_argument("output")
    args=p.parse_args()
    result=run(load(args.rows))
    result["source_sha256"]=hashlib.sha256(Path(args.rows).read_bytes()).hexdigest()
    Path(args.output).write_text(json.dumps(result,indent=2)+"\n")
