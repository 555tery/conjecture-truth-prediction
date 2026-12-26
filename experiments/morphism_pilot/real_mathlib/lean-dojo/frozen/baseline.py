import argparse,json,re,subprocess,pathlib,os,collections
p=argparse.ArgumentParser()
p.add_argument("manifest")
p.add_argument("root")
p.add_argument("output")
p.add_argument("--modules",type=int,default=3)
p.add_argument("--states",type=int,default=24)
p.add_argument("--family-disjoint",action="store_true")
p.add_argument("--domain",required=True)
args=p.parse_args()
root=pathlib.Path(args.root).resolve()
out=pathlib.Path(args.output).resolve();out.mkdir(parents=True,exist_ok=True)
data=json.loads(pathlib.Path(args.manifest).read_text())
selected=[r for r in data["selected"] if r["family"]==args.domain]
modules=list(dict.fromkeys(r["file_path"] for r in selected))
assert len(selected)==18 and len(modules)==3
(out/"selection.json").write_text(json.dumps(dict(selected=selected,modules=modules),indent=2))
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
        states={}; emitted=collections.defaultdict(list)
        for l in result.stdout.splitlines():
            if l.startswith("DOJO_STATE "):
                _,sid,s=l.split(" ",2);states[sid]=json.loads(s)
            elif l.startswith("DOJO_ROW "):
                _,sid,i,fs,app,close,two,n,hb=l.split()
                emitted[sid].append((int(i),list(map(int,fs.split(","))),app=="true",close=="true",two=="true",int(n),int(hb)))
        for r in subset:
            sid=r["state_id"]
            if len(emitted[sid])!=16 or sid not in states: continue
            # Compare original benchmark state text for an independent check;
            # whitespace-normalized exact equality only, never dedup by printed state.
            norm=lambda s:" ".join(s.split())
            if norm(states[sid])!=norm(r.get("state_before","")): continue
            for i,x,app,close,two,n,hb in emitted[sid]:
                f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,lft,rgt=x
                tier=[85*f0,80*f1+18*f3,60*f2,60*f2,100*f4+10,75*f3,32*f3,9,55*f5,49*f6,36*f7,37*f8,20,5,5,5][i]
                rows.append(dict(state_id=sid,theorem_id=r.get("full_name"),family=path.split("/")[1],subfamily=r.get("domain"),split=r.get("split","train"),action=i,priority=tier,features=x,applicable=int(app),bounded=int(close or two),cost=hb,censored=not(close or two),exact_match=(lft if i==2 else rgt if i==3 else 0),source_line=r["source_line"],path=path))
        status.append(dict(path=path,returncode=0,probes=len(states),exact_matched=len({r["state_id"] for r in rows if r["path"]==path})))
    except subprocess.TimeoutExpired:status.append(dict(path=path,timeout=True))
    finally:f.write_text(original)
(out/"rows.jsonl").write_text("".join(json.dumps(r)+"\n" for r in rows))
(out/"status.json").write_text(json.dumps(status,indent=2))
print(json.dumps(dict(status=status,rows=len(rows),states=len({r["state_id"] for r in rows}),by_split=dict(collections.Counter(r["split"] for r in rows)),families=sorted({(r["split"],r["family"]) for r in rows}),applicable=sum(r["applicable"] for r in rows),bounded=sum(r["bounded"] for r in rows)),indent=2))
if not rows: raise SystemExit("no exact-matched LeanDojo states replayed")
