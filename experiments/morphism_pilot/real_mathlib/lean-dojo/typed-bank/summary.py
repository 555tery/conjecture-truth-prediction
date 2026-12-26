import json,collections,sys,pathlib
p=pathlib.Path(sys.argv[1])
rows=[json.loads(x) for x in (p/"rows.jsonl").read_text().splitlines() if x]
groups=collections.defaultdict(list)
for r in rows:groups[(r["split"],r["state_id"])].append(r)
out={}
for split in ("train","validation","test"):
    g=[rs for (s,_),rs in groups.items() if s==split]
    out[split]={"states":len(g)}
    for label in ("direct","bounded"):
        out[split][label]={}
        for mode in ("static","local","all","all_cap16"):
            vals=[]
            for rs in g:
                src=[r for r in rs if mode in ("all","all_cap16") or r["candidate_origin"] in (("static","local") if mode=="local" else ("static",))]
                src=sorted(src,key=lambda r:(-r["priority"],-r["exact_match"],r["bank_index"]))
                if mode=="all_cap16":src=src[:16]
                hit=next((i for i,r in enumerate(src,1) if r[label]),len(src))
                vals.append((any(r[label] for r in src),hit,sum(r["cost"] for r in src[:hit]),sum(r["direct_cost"] for r in src[:hit]),len(src)))
            out[split][label][mode]={"witness_states":sum(v[0] for v in vals),"checks_to_witness_or_end":sum(v[1] for v in vals),"offline_hb":sum(v[2] for v in vals),"first_action_hb":sum(v[3] for v in vals),"total_candidates":sum(v[4] for v in vals),"generation_hb":sum(rs[0]["generation_hb"] for rs in g) if mode!="static" else 0}
out["total_rows"]=len(rows)
out["applicable"]=sum(r["applicable"] for r in rows)
out["direct"]=sum(r["direct"] for r in rows)
out["bounded"]=sum(r["bounded"] for r in rows)
(p/"summary.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
