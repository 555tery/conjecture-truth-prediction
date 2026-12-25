import json,pathlib,sys
rows=[]
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("HARD_PREFIX_RESULT "):
        _,name,budget,geom,solved,*nums=line.split()
        rows.append(dict(name=name,budget=int(budget),geometry=geom=="true",solved=solved=="true",**dict(zip(["attempts","rejected","unchanged","expanded","differingOrder","heartbeats","ms"],map(int,nums)))))
assert len(rows)==48,len(rows)
assert all(r["attempts"]<=r["budget"] for r in rows)
assert len({(r["name"],r["budget"],r["geometry"]) for r in rows})==len(rows)
summary={}
for b in sorted({r["budget"] for r in rows}):
    summary[str(b)]={}
    for g in [False,True]:
        group=[r for r in rows if r["budget"]==b and r["geometry"]==g]
        summary[str(b)][str(g)]={k:sum(int(r[k]) for r in group) for k in ["solved","attempts","expanded","differingOrder","heartbeats","ms"]}
print(json.dumps({"summary":summary,"rows":rows},indent=2))
