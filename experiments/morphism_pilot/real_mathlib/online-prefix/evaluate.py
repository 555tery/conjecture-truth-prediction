import json, pathlib, sys
rows=[]
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("PREFIX_RESULT "):
        _,name,budget,geom,solved,*nums=line.split()
        rows.append(dict(name=name,budget=int(budget),geometry=geom=="true",solved=solved=="true",**dict(zip(["attempts","rejected","unchanged","expanded","heartbeats","ms"],map(int,nums)))))
assert len(rows)==72, len(rows)
assert all(r["attempts"]<=r["budget"] for r in rows)
assert len({(r["name"],r["budget"],r["geometry"]) for r in rows})==len(rows)
summary={}
for budget in sorted({r["budget"] for r in rows}):
    summary[str(budget)]={}
    for geom in [False,True]:
        group=[r for r in rows if r["budget"]==budget and r["geometry"]==geom]
        summary[str(budget)][str(geom)]={k:sum(int(r[k]) for r in group) for k in ["solved","attempts","expanded","heartbeats","ms"]}
print(json.dumps({"summary":summary,"rows":rows},indent=2))
