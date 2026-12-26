import collections,hashlib,io,json,os,subprocess,zipfile
repo=os.environ["GITHUB_REPOSITORY"]
def artifact(id,digest):
    data=subprocess.check_output(["gh","api",f"/repos/{repo}/actions/artifacts/{id}/zip"])
    assert hashlib.sha256(data).hexdigest()==digest
    return zipfile.ZipFile(io.BytesIO(data))
idx=artifact(17896368761,"2d5ede0677103aaf8543dd0082a3c5a65c182fabc27bbaebb0e01f038c8a31f7")
native=json.loads(idx.read("INDEX_RESULTS.json"))["runs"]
typed=artifact(17895858886,"6ec4c73759501c4fb11a0fe55f741608eae569b0ee56bc1df14adee82b0c4148")
rows=[json.loads(l) for l in typed.read(next(n for n in typed.namelist() if n.endswith("rows.jsonl"))).decode().splitlines() if l]
tg=collections.defaultdict(list)
for r in rows:tg[r["state_id"]].append(r)
out={}
for label,run in native.items():
    ng=collections.defaultdict(list)
    for r in run["rows"]:ng[r["state_id"]].append(r)
    ids=set(ng)&set(tg)
    assert all(ng[i][0]["path"]==tg[i][0]["path"] and ng[i][0]["split"]==tg[i][0]["split"] for i in ids)
    result={}
    for split in ["all","train","validation","test"]:
        ss=sorted(i for i in ids if split=="all" or tg[i][0]["split"]==split)
        result[split]=dict(states=len(ss),ids=ss,native={str(m):sum(any(r["mode"]==m and r["solved"] for r in ng[i]) for i in ss) for m in range(3)},typed={mode:sum(any(r["bounded"] and pred(r) for r in tg[i]) for i in ss) for mode,pred in [("static",lambda r:r["action"]<16),("all",lambda r:True)]})
    out[label]=result
print(json.dumps({"scope":"Exact shared IDs; witness coverage only, different action/continuation/heartbeat budgets", "results":out},indent=2))
open("JOIN_RESULTS.json","w").write(json.dumps(out,indent=2)+"\n")
