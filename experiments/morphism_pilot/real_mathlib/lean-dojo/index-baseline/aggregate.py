import collections,hashlib,io,json,os,subprocess,zipfile
from pathlib import Path
repo=os.environ["GITHUB_REPOSITORY"]
def api(path):
    return subprocess.check_output(["gh","api",path])
def artifact(id,digest):
    data=api(f"/repos/{repo}/actions/artifacts/{id}/zip")
    assert hashlib.sha256(data).hexdigest()==digest.removeprefix("sha256:")
    return zipfile.ZipFile(io.BytesIO(data))
def find(z,suffix):
    return next(n for n in z.namelist() if n.endswith(suffix))
frozen=artifact(17896695654,"a4cb3915d89b72653479e81f4ee8684af9311124f6f6a773d4f2565dc9917b95")
sel=json.loads(frozen.read(find(frozen,"selection.json")))["selected"]
selected={r["state_id"]:r for r in sel}
first_by_domain={}
for r in sel:
    domain=r["file_path"].split("/")[1]
    first_by_domain[domain]=min(first_by_domain.get(domain,r["file_path"]),r["file_path"])
lex={sid for sid,r in selected.items() if r["file_path"]==first_by_domain[r["file_path"].split("/")[1]]}
def get(run):
    a=json.loads(api(f"/repos/{repo}/actions/runs/{run}/artifacts"))["artifacts"]
    rows=[]; ledger=[]; provenance=[]
    for ent in a:
        if not ent["name"].startswith("dojo-index-"): continue
        z=artifact(ent["id"],ent["digest"])
        provenance.append({k:ent[k] for k in ("id","name","digest")})
        try:
            status=json.loads(z.read(find(z,"status.json")))
            ledger+=status
            rows.extend(json.loads(l) for l in z.read(find(z,"rows.jsonl")).decode().splitlines() if l)
        except StopIteration:
            ledger.append(dict(artifact=ent["id"],error="missing rows/status"))
    groups=collections.defaultdict(list)
    for r in rows:
        assert r["state_id"] in selected
        groups[r["state_id"]].append(r)
    assert all(sorted(x["mode"] for x in rs)==[0,1,2] for rs in groups.values())
    return rows,ledger,provenance
def summarize(rows,ids):
    rs=[r for r in rows if r["state_id"] in ids]
    result={}
    for split in ("all","train","validation","test"):
        xs=[r for r in rs if split=="all" or r["split"]==split]
        result[split]={str(m):dict(states=len(ys),solved=sum(r["solved"] for r in ys),attempts=sum(r["attempts"] for r in ys),hb=sum(r["hb"] for r in ys),ms=sum(r["ms"] for r in ys),retrieved=sum(r["retrieved"] for r in ys),timeouts=sum(r["timeout"] for r in ys)) for m in range(3) for ys in [[r for r in xs if r["mode"]==m]]}
        result[split]["prep"]={k:sum(r.get(k,0) for r in xs if r["mode"]==0) for k in ("prep_hb","prep_ms","prep_ok")}
    return result
runs={}
for label,run in [("cold",51907887239),("warm",51908243819)]:
    rows,ledger,a=get(run)
    ids={r["state_id"] for r in rows}
    runs[label]=dict(run=run,artifacts=a,modules=ledger,accepted=len(ids),selected=126,lex_selected=len(lex),lex_accepted=len(ids&lex),missing=sorted(set(selected)-ids),full=summarize(rows,ids),lex=summarize(rows,ids&lex),lex_ids=sorted(ids&lex),rows=rows)
inter=set(r["state_id"] for r in runs["cold"]["rows"])&set(r["state_id"] for r in runs["warm"]["rows"])
for r in runs.values():r["paired_cold_warm"]=summarize(r["rows"],inter)
out=dict(scope="Native indexed symbolic baseline, incomplete module replay due native async scoped-heartbeat task errors; warm/cold separate.",policy={"0":"fixed 16 bank up to two steps","1":"native exact? solveByElim depth6","2":"native index top32 plus solve_by_elim"},runs=runs)
Path("INDEX_RESULTS.json").write_text(json.dumps(out,indent=2)+"\n")
for label,r in runs.items(): print(label,json.dumps({k:r[k] for k in ("accepted","lex_accepted","full","lex","paired_cold_warm")},indent=2))
