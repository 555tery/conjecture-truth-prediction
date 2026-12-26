import collections, hashlib, json, pathlib, re, sys, zipfile
source, root, out = map(pathlib.Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
domains = {"train":["Analysis","Probability","MeasureTheory"],"validation":["Geometry","Combinatorics"],"test":["NumberTheory","Topology"]}
exclude = set("""Mathlib/NumberTheory/PellMatiyasevic.lean
Mathlib/Topology/Separation.lean
Mathlib/NumberTheory/Pell.lean
Mathlib/NumberTheory/Divisors.lean
Mathlib/Topology/EMetricSpace/Basic.lean
Mathlib/Analysis/Convolution.lean
Mathlib/Analysis/Asymptotics/Asymptotics.lean
Mathlib/Combinatorics/Enumerative/Composition.lean
Mathlib/NumberTheory/Zsqrtd/Basic.lean
Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean
Mathlib/Topology/StoneCech.lean
Mathlib/Analysis/Seminorm.lean
Mathlib/Probability/Process/Stopping.lean
Mathlib/Combinatorics/Configuration.lean
Mathlib/MeasureTheory/Measure/MeasureSpace.lean""".splitlines())
def score(x):
    return hashlib.sha256(("dojo-frozen-typed-v1\0"+x).encode()).hexdigest()
def pos(x):
    if isinstance(x,dict): return int(x.get("line",0))
    if isinstance(x,list): return int(x[0])
    return 0
byfile=collections.defaultdict(list)
rejected=collections.Counter()
with zipfile.ZipFile(source) as z:
    for s in ("train","validation","test"):
        for l in z.read(s+".jsonl").decode().splitlines():
            r=json.loads(l); path=r["file_path"]
            if path in exclude or not path.startswith("Mathlib/") or any(t in (path+"/"+r["full_name"]).lower() for t in ("jespers","burnside","brace","quandle","collatz")):
                rejected["excluded"]+=1; continue
            if r["commit"]!="29dcec074de168ac2bf835a77ef68bbe069194c5" or r["step_index"]<2:
                rejected["nonintermediate"]+=1; continue
            if len(r["state_before"])<120:
                rejected["small_state"]+=1; continue
            byfile[path].append(r)
eligible={}
for path, rows in byfile.items():
    f=root/path
    if not f.is_file(): rejected["missing_source"]+=len(rows); continue
    lines=f.read_text().splitlines()
    matches=[]
    for r in rows:
        t=r["tactic"].strip()
        start,end=pos(r["start"]),pos(r["end"])
        if "\n" in t or not t or not start or end<start: rejected["not_single_line"]+=1;continue
        hits=[i for i in range(start-1,min(end,len(lines))) if lines[i].strip()==t and lines[i].startswith((" ","\t"))]
        if len(hits)!=1: rejected["not_unique"]+=1; continue
        idx=hits[0]
        if idx==0 or lines[idx-1].rstrip().endswith(("<;>",";","=>","|","(","[",",")): rejected["continuation_risk"]+=1;continue
        matches.append(dict(r,source_line=idx+1))
    selected=[];theorems=set();seenlines=set()
    for r in sorted(matches,key=lambda r:score(r["full_name"]+"::"+str(r["step_index"]))):
        if r["full_name"] in theorems or r["source_line"] in seenlines:continue
        selected.append(r);theorems.add(r["full_name"]);seenlines.add(r["source_line"])
    if len(selected)>=6:eligible[path]=selected
rows=[];shortfalls=[];modulecounts={}
names=set()
for split, ds in domains.items():
    for d in ds:
        files=sorted([p for p in eligible if p.split("/")[1]==d],key=score)
        choice=files[:3]
        modulecounts[d]={"available_modules":len(files),"selected_modules":choice}
        if len(choice)<3:shortfalls.append({"domain":d,"selected":len(choice)})
        for path in choice:
            for r in eligible[path][:6]:
                assert r["full_name"] not in names
                names.add(r["full_name"])
                rows.append(dict(r,split=split,state_id="frozen-"+str(len(rows)),family=d))
assert rows
for name in ("train","validation","test"):
    assert any(r["split"]==name for r in rows)
# All state selection criteria use prefix index, current state size and source alignment only.
summary={"source_artifact":17895710764,"source_commit":"29dcec074de168ac2bf835a77ef68bbe069194c5","domains":domains,"target":126,"selected":len(rows),"by_split":dict(collections.Counter(r["split"] for r in rows)),"modulecounts":modulecounts,"shortfalls":shortfalls,"rejections":dict(rejected),"excluded_modules":sorted(exclude)}
(out/"selection.json").write_text(json.dumps({"selected":rows,"modules":list(dict.fromkeys(r["file_path"] for r in rows))},indent=2)+"\n")
(out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary,indent=2))
