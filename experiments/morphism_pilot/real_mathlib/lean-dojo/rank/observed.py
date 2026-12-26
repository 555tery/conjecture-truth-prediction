import argparse
import collections
import hashlib
import json
import math
import re
from pathlib import Path
import numpy as np

CLASSES=("exact","rw","simp","refine","have","rcases","apply","constructor","intro","cases","rfl","other")
ALIAS={"rintro":"intro","intros":"intro","simpa":"simp","simp_all":"simp","erw":"rw","rwa":"rw","obtain":"rcases","aesop":"other","exact_mod_cast":"exact"}
SYMBOLS=("∀","∃","∧","∨","↔","→","=","≠","<","≤","≥","∈","∉","¬","⊆","∪","∩","+","*","^","/","|","⟨","[","{","(","fun","False","True")

def head(t):
    m=re.match(r"\s*([a-zA-Z_][\w']*)",t)
    k=m.group(1) if m else ""
    k=ALIAS.get(k,k)
    return k if k in CLASSES else "other"

def parts(s):
    before,sep,goal=s.rpartition("⊢")
    hyps=[]
    for line in before.splitlines():
        if ":" in line:
            hyps.append(line.split(":",1)[1].strip())
    goal=goal.strip() if sep else s.strip()
    return hyps,goal

def compact(s):
    return re.sub(r"\s+","",s)

def features(s):
    hyps,goal=parts(s)
    exact=int(any(compact(h)==compact(goal) for h in hyps))
    symmetrical=int("=" in goal and any(compact(h)=="=".join(reversed(compact(goal).split("=",1))) for h in hyps))
    x=[len(s),len(goal),len(hyps),s.count("⊢"),s.count("\n"),exact,symmetrical,
       len(re.findall(r"\b\w+\b",goal)),len(set(re.findall(r"\b\w+\b",goal)))]
    x.extend(goal.count(t) for t in SYMBOLS)
    x.extend(sum(h.count(t) for h in hyps) for t in SYMBOLS)
    return [math.log1p(v) for v in x]

def rule(s):
    hyps,g=parts(s)
    k=compact(g)
    if any(compact(h)==k for h in hyps): return "exact"
    if g.startswith("∀") or g.startswith("¬") or "→" in g: return "intro"
    if "↔" in g or "∧" in g or g.startswith("∃"): return "constructor"
    if any("∨" in h or "∧" in h or "∃" in h for h in hyps): return "rcases"
    if "=" in g:
        a,b=map(compact,g.split("=",1))
        if a==b: return "rfl"
        if any("=" in h for h in hyps): return "rw"
        return "simp"
    return "exact"

def load(path):
    return [json.loads(l) for l in path.read_text().splitlines() if l.strip()]

def counts(y,p,groups):
    hit=y==p
    fam={g:float(np.mean(hit[groups==g])) for g in sorted(set(groups))}
    cls={c:float(np.mean(hit[y==i])) for i,c in enumerate(CLASSES) if np.any(y==i)}
    return dict(n=len(y),accuracy=float(np.mean(hit)),family_macro=float(np.mean(list(fam.values()))),class_macro=float(np.mean(list(cls.values()))),per_class=cls,per_family=fam)

def main(path,out):
    data={s:load(path/(s+".jsonl")) for s in ("train","validation","test")}
    domains={s:{r["domain"] for r in rs} for s,rs in data.items()}
    theorems={s:{(r["file_path"],r["full_name"]) for r in rs} for s,rs in data.items()}
    for a,b in (("train","validation"),("train","test"),("validation","test")):
        assert not domains[a]&domains[b] and not theorems[a]&theorems[b]
    X={s:np.array([features(r["state_before"]) for r in rs],dtype=np.float64) for s,rs in data.items()}
    y={s:np.array([CLASSES.index(head(r["tactic"])) for r in rs]) for s,rs in data.items()}
    mu=X["train"].mean(axis=0); std=np.maximum(X["train"].std(axis=0),.01)
    X={s:np.column_stack([np.ones(len(v)),np.clip((v-mu)/std,-8,8)]) for s,v in X.items()}
    W=np.zeros((X["train"].shape[1],len(CLASSES)))
    T=np.eye(len(CLASSES))[y["train"]]
    for i in range(250):
        L=X["train"]@W
        P=np.exp(L-L.max(axis=1,keepdims=True));P/=P.sum(axis=1,keepdims=True)
        W-=.1*(X["train"].T@(P-T)/len(T)+.002*W)
    freq=int(np.argmax(np.bincount(y["train"],minlength=len(CLASSES))))
    result={"scope":"observed tactic class imitation, not counterfactual utility or online proof success","classes":CLASSES,"features":"counts/log1p of current printed hypotheses and goal symbols, no identifiers, path, theorem, historical or future tactics; approximate textual match","source_hashes":{s:hashlib.sha256((path/(s+".jsonl")).read_bytes()).hexdigest() for s in data},"train_domains":len(domains["train"]),"splits":{}}
    for s,rs in data.items():
        g=np.array([r["domain"] for r in rs]);l=X[s]@W
        p=np.argmax(l,axis=1)
        top3=np.argsort(l,axis=1)[:,-3:]
        result["splits"][s]={"labels":dict(collections.Counter(CLASSES[i] for i in y[s])),"frequency":counts(y[s],np.full(len(rs),freq),g),"structural_rule":counts(y[s],np.array([CLASSES.index(rule(r["state_before"])) for r in rs]),g),"logistic":counts(y[s],p,g),"logistic_top3":float(np.mean(np.any(top3==y[s][:,None],axis=1)))}
    out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({s:{m:{k:v for k,v in r[m].items() if k not in ("per_class","per_family")} for m in ("frequency","structural_rule","logistic")} | {"labels":r["labels"],"logistic_top3":r["logistic_top3"]} for s,r in result["splits"].items()},indent=2))

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("data",type=Path);p.add_argument("output",type=Path);a=p.parse_args();main(a.data,a.output)
