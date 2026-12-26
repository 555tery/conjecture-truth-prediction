import json,pathlib,sys
rows=[]
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("LAZY_PREACTION_RESULT "):
        _,name,budget,mode,solved,*nums=line.split()
        rows.append(dict(name=name,budget=int(budget),mode=int(mode),solved=solved=="true",**dict(zip(["attempts","rejected","expanded","maxDepth","heartbeats","ms"],map(int,nums)))))
assert rows and len(rows)==len({(r["name"],r["budget"],r["mode"]) for r in rows})
assert all(0<=r["attempts"]<=r["budget"] and r["rejected"]<=r["attempts"] for r in rows)
names={r["name"] for r in rows}
modes=sorted({r["mode"] for r in rows})
assert modes in ([0,1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,3,4,5])
assert {(n,b,m) for n in names for b in [104,260] for m in modes}=={(r["name"],r["budget"],r["mode"]) for r in rows}
summary={}
for b in [104,260]:
    summary[str(b)]={}
    for m in modes:
        group=[r for r in rows if r["budget"]==b and r["mode"]==m]
        summary[str(b)][str(m)]={k:sum(int(r[k]) for r in group) for k in ["solved","attempts","rejected","expanded","heartbeats","ms"]}
print(json.dumps({"mode":{"0":"bank-order","1":"symbolic-preexecution","2":"symbolic-plus-residual","3":"symbolic-stratum-residual","4":"typed-choice-tier-residual","5":"typed-tier-deterministic-side-match"},"summary":summary,"rows":rows},indent=2))
