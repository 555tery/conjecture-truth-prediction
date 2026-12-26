import argparse,json,re,subprocess,pathlib,os,collections
p=argparse.ArgumentParser()
p.add_argument("manifest")
p.add_argument("root")
p.add_argument("output")
p.add_argument("--modules",type=int,default=3)
p.add_argument("--states",type=int,default=24)
p.add_argument("--family-disjoint",action="store_true")
p.add_argument("--frozen",action="store_true")
p.add_argument("--domain",default="")
args=p.parse_args()
root=pathlib.Path(args.root).resolve()
out=pathlib.Path(args.output).resolve();out.mkdir(parents=True,exist_ok=True)
data=json.loads(pathlib.Path(args.manifest).read_text())
frozen=data if args.frozen else None
if isinstance(data,dict): data=data.get("rows",data.get("samples",data.get("states",[])))
byfile=collections.defaultdict(list)
for row in data:
    path=row.get("file_path")
    if path and row.get("step_index",0)>0 and row.get("tactic"): byfile[path].append(row)
# Frozen order from manifest. Select only complete, unique single-line standalone tactics
# in the original theorem's source span, not a re-elaborated goal string.
def pos(x):
    if isinstance(x,dict): return int(x.get("line",0)),int(x.get("column",0))
    if isinstance(x,list): return int(x[0]),int(x[1])
    return 0,0
selected=[]; misses=[]; modules=[]; completed_splits=set();used_domains=set();split_counts=collections.Counter()
for path, rs in sorted(byfile.items() if not frozen else [],key=lambda kv:(kv[1][0].get("split",""),-len(kv[1]),kv[0])):
    if len(modules)>=args.modules or len(selected)>=args.states: break
    split=rs[0].get("split","train")
    domain=rs[0].get("domain",path.split("/")[1])
    if args.family_disjoint:
        if domain in used_domains or split_counts[split]>=args.modules//3: continue
        if path in {"Mathlib/NumberTheory/PellMatiyasevic.lean","Mathlib/Topology/Separation.lean","Mathlib/NumberTheory/Pell.lean"}:continue
    elif split in completed_splits: continue
    f=root/path
    if not f.is_file(): continue
    lines=f.read_text().splitlines()
    found=[]
    for r in rs:
        if len(found)>=max(1,args.states//args.modules): break
        start,_=pos(r["start"]);end,_=pos(r["end"])
        tactic=r["tactic"].strip()
        if not tactic or "\n" in tactic or not start or end<start: continue
        matches=[i for i in range(max(0,start-1),min(end,len(lines))) if lines[i].strip()==tactic and lines[i].startswith((" ","\t"))]
        if len(matches)!=1: misses.append(dict(path=path,theorem=r.get("full_name"),step=r["step_index"],reason="not unique standalone line"));continue
        idx=matches[0]
        # Don't insert into a continuation or after a combinator line.
        if idx==0 or lines[idx-1].rstrip().endswith(("<;>",";","=>","|","(","[",",")): continue
        if any(x["source_line"]==idx+1 for x in found):continue
        found.append(dict(r,source_line=idx+1,state_id="s"+str(len(selected)+len(found))))
    if not found: continue
    selected.extend(found);modules.append(path);completed_splits.add(split);used_domains.add(domain);split_counts[split]+=1
if frozen:
    selected=[r for r in frozen["selected"] if not args.domain or r["file_path"].split("/")[1]==args.domain]
    modules=sorted({r["file_path"] for r in selected})
(out/"selection.json").write_text(json.dumps(dict(selected=selected,misses=misses,modules=modules),indent=2))
if not selected: raise SystemExit("no replayable original source locations")
rows=[]; status=[]
for path in modules:
    f=root/path
    original=f.read_text()
    lines=original.splitlines(keepends=True)
    subset=[r for r in selected if r["file_path"]==path]
    for r in sorted(subset,key=lambda x:x["source_line"],reverse=True):
        idx=r["source_line"]-1
        indent=re.match(r"\s*",lines[idx]).group()
        lines.insert(idx,indent+"dojo_probe "+json.dumps(r["state_id"])+"\n")
    # imports are part of module header; insert before first import, after copyright.
    first=next((i for i,l in enumerate(lines) if re.match(r"^import\s",l)),0)
    lines.insert(first,"import DojoProbe\n")
    f.write_text("".join(lines))
    try:
        result=subprocess.run(["lake","env","bash","-c",'export LEAN_PATH="$(dirname "$PWD"):$LEAN_PATH"; lean -DmaxHeartbeats=0 "$1"',"probe",path],cwd=root,capture_output=True,text=True,timeout=240)
        log=result.stdout+"\n"+result.stderr
        (out/(path.replace("/","_")+".log")).write_text(log)
        if result.returncode:
            print(path, log[:12000], flush=True)
            status.append(dict(path=path,returncode=result.returncode));continue
        states={}; preparation={}; emitted=collections.defaultdict(list)
        for l in result.stdout.splitlines():
            if l.startswith("DOJO_STATE "):
                _,sid,s=l.split(" ",2);states[sid]=json.loads(s)
            elif l.startswith("DOJO_PREP "):
                _,sid,ok,hb,ms=l.split();preparation[sid]=dict(prep_ok=ok=="true",prep_hb=int(hb),prep_ms=int(ms))
            elif l.startswith("DOJO_INDEX "):
                _,sid,m,ok,n,k,hb,ms,to=l.split()
                emitted[sid].append(dict(mode=int(m),solved=ok=="true",attempts=int(n),retrieved=int(k),hb=int(hb),ms=int(ms),timeout=to=="true"))
        for r in subset:
            sid=r["state_id"]
            if len(emitted[sid])!=3 or sid not in states: continue
            # Compare original benchmark state text for an independent check;
            # whitespace-normalized exact equality only, never dedup by printed state.
            norm=lambda s:" ".join(s.split())
            if norm(states[sid])!=norm(r.get("state_before","")): continue
            for row in emitted[sid]:
                rows.append(dict(row,**preparation.get(sid,{}),state_id=sid,theorem_id=r.get("full_name"),family=r.get("domain",path.split("/")[1]),split=r.get("split","train"),path=path))
        status.append(dict(path=path,returncode=0,probes=len(states),exact_matched=len({r["state_id"] for r in rows if r["path"]==path})))
    except subprocess.TimeoutExpired:status.append(dict(path=path,timeout=True))
    finally:f.write_text(original)
(out/"rows.jsonl").write_text("".join(json.dumps(r)+"\n" for r in rows))
(out/"status.json").write_text(json.dumps(status,indent=2))
print(json.dumps(dict(status=status,rows=len(rows),states=len({r["state_id"] for r in rows}),by_split=dict(collections.Counter(r["split"] for r in rows)),families=sorted({(r["split"],r["family"]) for r in rows}),summary={str(m):dict(states=len(z),solved=sum(r["solved"] for r in z),attempts=sum(r["attempts"] for r in z),retrieved=sum(r["retrieved"] for r in z),hb=sum(r["hb"] for r in z),ms=sum(r["ms"] for r in z),timeouts=sum(r["timeout"] for r in z)) for m in range(3) for z in [[r for r in rows if r["mode"]==m]]}),indent=2))
if not rows: raise SystemExit("no exact-matched LeanDojo states replayed")
