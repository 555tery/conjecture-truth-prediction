import pathlib,sys,json
rows=[]
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("LAZY_PREACTION_RESULT "):
        _,name,budget,mode,solved,*nums=line.split()
        rows.append(dict(name=name,budget=int(budget),mode=int(mode),solved=solved=="true",**dict(zip(["attempts","rejected","expanded","maxDepth","heartbeats","ms","noops"],map(int,nums)))))
assert len(rows)==48 and len({(r["name"],r["budget"],r["mode"]) for r in rows})==48
assert all(r["attempts"]<=r["budget"] and r["rejected"]+r["noops"]<=r["attempts"] for r in rows)
summary={f"{b}-{m}":{k:sum(int(r[k]) for r in rows if r["budget"]==b and r["mode"]==m) for k in ["solved","attempts","rejected","expanded","heartbeats","ms","noops"]} for b in [104,260] for m in [1,3]}
print(json.dumps(dict(summary=summary,rows=rows),indent=2))
