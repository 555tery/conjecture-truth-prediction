import json,pathlib,sys
rows=[]
keys="depth budget attempts rejected expanded depthFrontiers certified sourceCertified firstAt firstSourceAt minDepth minSourceDepth minPathHB certificateFailures".split()
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("HEADROOM "):
        _,name,*vals=line.split()
        row=dict(name=name,**dict(zip(keys,map(int,vals[:len(keys)]))), capHit=vals[-3]=="true",heartbeats=int(vals[-2]),ms=int(vals[-1]))
        row["status"]="certified" if row["certified"] else ("budget_unknown" if row["capHit"] else "no_certificate_in_depth_bounded_tree")
        rows.append(row)
assert len(rows)==10,len(rows)
assert len({(r["name"],r["depth"]) for r in rows})==10
assert all(r["attempts"]<=r["budget"] and r["sourceCertified"]<=r["certified"] and r["certificateFailures"]==0 for r in rows)
assert any(r["certified"] and r["sourceCertified"] for r in rows)
print(json.dumps(dict(rows=rows,scope="Finite fixed tactic tree; no global nonexistence claim; source occurrence direct only; minimum is observed, oracle path cost excludes failed siblings and setup."),indent=2))
