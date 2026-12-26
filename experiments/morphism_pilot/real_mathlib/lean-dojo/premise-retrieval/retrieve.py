import collections, hashlib, json, math, pathlib, re, sys, tarfile, zipfile, heapq, time, functools
archive, sample, dest = map(pathlib.Path,sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
def toks(s):
    return [t.lower() for t in re.findall(r"[^\W_]+|[∧∨¬∀∃⊢↔→≤≥≠∈∉⊆∪∩=+*/^]",s) if len(t)>1 or not t.isalpha()]
def pos(p):
    if isinstance(p,dict): return (int(p["line"]),int(p.get("column",p.get("col",0))))
    return tuple(p)
def hashrow(r):return hashlib.sha256((r["file_path"]+r["full_name"]+str(r["step_index"])).encode()).hexdigest()
with tarfile.open(archive) as t:
    members=[m for m in t.getmembers() if m.isfile()]
    inventory=[(m.name,m.size) for m in members]; print("ARCHIVE",json.dumps(inventory),flush=True)
    c=[m for m in members if m.name.endswith("corpus.jsonl")]
    if len(c)!=1:
        (dest/"results.json").write_text(json.dumps({"inventory":inventory,"failure":"no unique corpus.jsonl"},indent=2));sys.exit(0)
    files={}; docs=[]; postings=collections.defaultdict(list)
    tm=time.monotonic()
    for b in t.extractfile(c[0]):
        row=json.loads(b);path=row["path"];indices=[]
        for p in row["premises"]:
            n=p.get("full_name")
            if not n or "user__.n" in n or not p.get("code") or n.startswith("[") and n.endswith("]"):continue
            counts=collections.Counter(toks(p["code"]+" "+n));i=len(docs)
            docs.append((path,n,pos(p["start"]),pos(p["end"]),sum(counts.values())))
            indices.append(i)
            for token,cnt in counts.items():postings[token].append((i,cnt))
        files[path]=(row["imports"],indices)
    print("INDEX",len(files),len(docs),"seconds",time.monotonic()-tm,flush=True)
@functools.lru_cache(maxsize=None)
def trans(path):
    result=set()
    for p in files[path][0]:
        if p not in files: raise ValueError("Missing imported file "+p)
        result.add(p);result.update(trans(p))
    return frozenset(result)
avg=sum(d[-1] for d in docs)/len(docs)
with zipfile.ZipFile(sample) as z: rows=[json.loads(l) for l in z.read("test.jsonl").decode().splitlines() if l]
rows=sorted(rows,key=hashrow)[:256]
stats=collections.Counter();groups=collections.defaultdict(collections.Counter); detail=[]
for r in rows:
    stats["selected"]+=1; gr=groups[r["domain"]];gr["selected"]+=1
    a=r["annotated_tactic"]
    if not isinstance(a,list) or len(a)!=2:stats["bad_annotation"]+=1;continue
    pro=a[1]
    if not pro:stats["no_annotated_premise"]+=1;continue
    path=r["file_path"]
    if path not in files:stats["missing_query_file"]+=1;continue
    deps=trans(path);curr=pos(r["start"])
    def avail(i):
        p,_,_,end,_=docs[i]
        return p in deps or (p==path and end<=curr)
    gold=set()
    for p in pro:
        pp=p.get("def_path");ppos=p.get("def_pos")
        if pp not in files or ppos is None: stats["unmapped_provenance"]+=1;continue
        ids=[i for i in files[pp][1] if docs[i][2]<=pos(ppos)<=docs[i][3]]
        if ids: gold.add(ids[0])
        else:stats["unmapped_provenance"]+=1
    stats["mapped_gold"]+=len(gold)
    valid={i for i in gold if avail(i)}
    stats["inaccessible_gold"]+=len(gold-valid)
    if not valid:stats["no_accessible_gold"]+=1;continue
    stats["evaluated"]+=1;gr["evaluated"]+=1;stats["gold"]+=len(valid);gr["gold"]+=len(valid)
    scores=collections.defaultdict(float)
    for token in set(toks(r["state_before"])):
        post=postings.get(token,[])
        idf=math.log(1+(len(docs)-len(post)+.5)/(len(post)+.5))
        for i,tf in post:
            if avail(i):scores[i]+=idf*tf*2.2/(tf+1.2*(.25+.75*docs[i][-1]/avg))
    top=heapq.nsmallest(100,scores,key=lambda i:(-scores[i],docs[i][0],docs[i][1]))
    for k in (1,8,16,32,64,100):
        hits=len(valid.intersection(top[:k]));stats[f"hit@{k}"]+=hits;stats[f"any@{k}"]+=int(hits>0)
        gr[f"hit@{k}"]+=hits;gr[f"any@{k}"]+=int(hits>0)
    detail.append({"theorem":r["full_name"],"step":r["step_index"],"gold":len(valid),"scored":len(scores),"hits":{k:len(valid.intersection(top[:k])) for k in (1,8,16,32,64,100)}})
result={"inventory":inventory,"files":len(files),"premises":len(docs),"stats":dict(stats),"domains":groups,"detail":detail,"method":"Untrained BM25 on printed state vs corpus declaration code/name, global document idf; filter candidates by transitive imports and prior same-file end position; annotate positives by location as ReProver common.py; index excludes empty/mutual/ill-formed entries as ReProver. Deterministic 256 test rows, zero-label queries excluded and reported; recall of observed premises not actual proof utility. No training, no source proof or gold provenance in ranking features. Rank scored nonzero overlaps only."}
(dest/"results.json").write_text(json.dumps(result,indent=2))
print("RESULT",json.dumps({k:v for k,v in result.items() if k not in ("detail","domains","inventory")}),flush=True)
