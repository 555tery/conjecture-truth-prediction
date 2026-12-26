import collections, pathlib, json, sys, zipfile, hashlib
root=pathlib.Path(sys.argv[1]);out=pathlib.Path(sys.argv[2]);out.mkdir(exist_ok=True)
with zipfile.ZipFile(root/"selection.zip") as z:
    selected=json.loads(z.read("selection.json"))["selected"]
manifest={r["state_id"]:r for r in selected}
domains=sorted({r["family"] for r in selected})
first={d:min(r["file_path"] for r in selected if r["family"]==d) for d in domains}
groups=collections.defaultdict(list);statuses=[];artifacts={}
for d in domains:
    f=root/(d+".zip")
    if not f.is_file():
        statuses.append({"domain":d,"artifact_missing":True});continue
    artifacts[d]=hashlib.sha256(f.read_bytes()).hexdigest()
    with zipfile.ZipFile(f) as z:
        ss=[n for n in z.namelist() if n.endswith("status.json")]
        rr=[n for n in z.namelist() if n.endswith("rows.jsonl")]
        if ss:statuses.extend(json.loads(z.read(ss[0])))
        if not rr:continue
        for line in z.read(rr[0]).decode().splitlines():
            r=json.loads(line);m=manifest[r["state_id"]]
            assert m["file_path"]==r["path"] and m["family"]==r["family"]==d and m["split"]==r["split"]
            groups[r["state_id"]].append(r)
states={}
for sid, rs in groups.items():
    assert len(rs)==16 and {r["action"] for r in rs}==set(range(16))
    sorted_rows=sorted(rs,key=lambda r:(-r["priority"],-r["exact_match"],r["action"]))
    tests=next((i for i,r in enumerate(sorted_rows,1) if r["bounded"]),16)
    m=manifest[sid]
    states[sid]={"path":m["file_path"],"split":m["split"],"family":m["family"],"applicable":sum(r["applicable"] for r in rs),"bounded":sum(r["bounded"] for r in rs),"witness":any(r["bounded"] for r in rs),"tests":tests,"offline_hb":sum(r["cost"] for r in sorted_rows[:tests])}
def report(selection):
    result={}
    for split in ("all","train","validation","test"):
        ids=[r["state_id"] for r in selection if split=="all" or r["split"]==split]
        rs=[states[sid] for sid in ids if sid in states]
        result[split]={"selected":len(ids),"matched":len(rs),"actions":16*len(rs),"witness_states":sum(r["witness"] for r in rs),"applicable":sum(r["applicable"] for r in rs),"bounded":sum(r["bounded"] for r in rs),"tests":sum(r["tests"] for r in rs),"offline_hb":sum(r["offline_hb"] for r in rs),"missing_ids":sorted(set(ids)-set(states))}
    return result
result={"freeze_artifact":17896695654,"baseline_run":51907876954,"artifacts":artifacts,"statuses":statuses,"first_module_subset":first,"full":report(selected),"paired_42_subset":report([r for r in selected if r["file_path"]==first[r["family"]]]),"states":states}
(out/"BASELINE_RESULTS.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items() if k!="states"},indent=2))
