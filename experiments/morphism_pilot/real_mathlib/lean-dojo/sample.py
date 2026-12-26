import collections
import hashlib
import json
import pathlib
import re
import sys
import tarfile

def score(x):
    return hashlib.sha256(("dojo-data-20261226\0"+x).encode()).hexdigest()

def domain(path):
    # Use an exact path subdomain, not the name of the theorem.
    parts=path.split("/")
    return "/".join(parts[1:3])

def permitted(path,name):
    # Conservative independent families; none of the recently used frozen cohorts or Jespers/Burnside.
    allow=("Mathlib/MeasureTheory/","Mathlib/Topology/","Mathlib/Probability/","Mathlib/Analysis/","Mathlib/NumberTheory/","Mathlib/Geometry/","Mathlib/Combinatorics/")
    bad=("Burnside","Brace","Quandle","Jespers","Collatz","Set/","Finset","Ring","Graph","Group","Matrix","Polynomial","OrderIso","Prod","LinearMap","Subgroup","Semiring","Nat/","Int/","List/","Option/","Function/","Sum/","Order/")
    return path.startswith(allow) and not any(t.lower() in (path+"/"+name).lower() for t in bad)

def head(t):
    return t.strip().split(maxsplit=1)[0] if t.strip() else ""

out=pathlib.Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
with tarfile.open(sys.argv[1]) as tar:
    members=[m for m in tar.getmembers() if m.isfile()]
    (out/"archive_inventory.json").write_text(json.dumps([m.name for m in members],indent=2))
    train=[m for m in members if re.search(r"(?:^|/)random/train\.json$",m.name)]
    assert len(train)==1,[(m.name,m.size) for m in members[:30]]
    roots=json.load(tar.extractfile(train[0]))
    assert isinstance(roots,list) and roots and "traced_tactics" in roots[0]
    decisions=collections.defaultdict(list)
    excluded=0; commits=collections.Counter(); tactics=collections.Counter()
    for th in roots:
        path=th["file_path"]; name=th["full_name"]
        if not permitted(path,name):
            excluded+=1;continue
        commits[th["commit"]]+=1
        ts=th["traced_tactics"]
        for j,x in enumerate(ts):
            # At least one preceding observed transition, exact adjacent printed-state continuity.
            if j==0 or not isinstance(x.get("state_before"),str) or not isinstance(x.get("state_after"),str):
                continue
            if not x["state_before"].strip() or x["state_before"]=="no goals":
                continue
            if ts[j-1].get("state_after")!=x["state_before"]:
                continue
            if x["state_after"]=="no goals":
                terminal=True
            else: terminal=False
            decisions[domain(path)].append({"commit":th["commit"],"url":th["url"],"file_path":path,"full_name":name,
                 "start":th.get("start"),"end":th.get("end"),"step_index":j,
                 "state_before":x["state_before"],"state_after":x["state_after"],
                 "tactic":x["tactic"],"annotated_tactic":x.get("annotated_tactic"),"terminal":terminal,
                 "prior_trace":ts[:j], "tactic_position":x.get("start"),"domain":domain(path)})
            tactics[head(x["tactic"])]+=1
    # Freeze domain split before ranking/filtering by tactic label. Domain independent; all rows of a theorem stay together.
    ds=sorted(decisions,key=score)
    assert len(ds)>=8,ds
    val=set(ds[::5]); test=set(ds[1::5]); sets={"train":[], "validation":[], "test":[]}
    for d in ds:
        split="validation" if d in val else "test" if d in test else "train"
        rr=sorted(decisions[d],key=lambda r:score(r["file_path"]+"::"+r["full_name"]+"::"+str(r["step_index"])))
        # Per-domain cap, per theorem cap, deterministic selection without labels.
        counts=collections.Counter()
        for r in rr:
            k=(r["file_path"],r["full_name"])
            if counts[k]>=3:continue
            if sum(counts.values())>=120:break
            counts[k]+=1; sets[split].append(r)
    summary={"source":"https://zenodo.org/records/12740403","archive":"leandojo_benchmark_4.tar.gz","archive_md5":"25e1ee60cd8925b9d2e8673ddcc34b4c","source_train_roots":len(roots),"excluded_roots":excluded,"commits":dict(commits),"source_fields":sorted(roots[0]),"tactic_fields":sorted(next(t for r in roots for t in r["traced_tactics"])),"eligible_states":sum(map(len,decisions.values())),"all_head_tactics":dict(tactics.most_common(30)),"domains":{d:len(decisions[d]) for d in ds},"splits":{}}
    for split,rows in sets.items():
        with (out/(split+".jsonl")).open("w") as f:
            for r in rows:f.write(json.dumps(r,ensure_ascii=False)+"\n")
        counts=collections.Counter(head(r["tactic"]) for r in rows)
        summary["splits"][split]={"states":len(rows),"roots":len({(r["file_path"],r["full_name"]) for r in rows}),"files":len({r["file_path"] for r in rows}),"domains":sorted({r["domain"] for r in rows}),"terminal":sum(r["terminal"] for r in rows),"heads":dict(counts.most_common(30)),"or_heads":{k:counts[k] for k in ["left","right","constructor","cases","rcases","by_cases","apply","exact"]},"or_text":sum("∨" in r["state_before"] for r in rows)}
    print(json.dumps(summary,indent=2,ensure_ascii=False))
    (out/"summary.json").write_text(json.dumps(summary,indent=2,ensure_ascii=False))
