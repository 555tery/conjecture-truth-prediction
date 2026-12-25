"""Predeclared exact pair-factor overlap scoring, same GAC survivors, no training or pruning."""
import argparse,collections,functools,gzip,hashlib,itertools,json,math,statistics,time
from pathlib import Path
FLOOR=-1e9
def read(p):
 with gzip.open(p,"rt")as f:
  for line in f:yield json.loads(line)
def bits(x):return tuple(i for i in range(x.bit_length())if x>>i&1)
def score(tables,domains,verify=False):
 active=[];base=0.;domain_sizes=tuple(map(len,domains))
 for scope,rows in tables:
  valid=[row for row in rows if all(v in domains[i]for i,v in zip(scope,row))]
  den=math.prod(domain_sizes[i]for i in scope);assert 0<len(valid)<=den
  if len(valid)==den:continue
  p=len(valid)/den;lp=math.log(p);base+=lp
  active.append((scope,valid,lp))
 correction=0.;pairs=0;zero=False;checked=0
 cache={}
 def project(i,shared):
  key=(i,shared)
  if key not in cache:
   scope,rows,_=active[i];idx=tuple(scope.index(j)for j in shared)
   cache[key]=collections.Counter(tuple(row[k]for k in idx)for row in rows)
  return cache[key]
 for i,j in itertools.combinations(range(len(active)),2):
  si,vi,li=active[i];sj,vj,lj=active[j]
  shared=tuple(sorted(q for q in set(si)&set(sj)if domain_sizes[q]>1))
  if not shared:continue
  a=project(i,shared);b=project(j,shared)
  joint=sum(a[k]*b[k]for k in a.keys()&b.keys())
  union=sorted(set(si)|set(sj));den=math.prod(domain_sizes[q]for q in union)
  assert 0<=joint<=den
  pairs+=1
  if verify and checked<2:
   V=set(vi);W=set(vj);idx={v:k for k,v in enumerate(union)}
   direct=sum(tuple(row[idx[v]]for v in si)in V and tuple(row[idx[v]]for v in sj)in W for row in itertools.product(*(domains[v]for v in union)))
   assert direct==joint;checked+=1
  if joint==0:zero=True
  else:correction+=math.log(joint/den)-li-lj
 return FLOOR if zero else base+correction,base,correction,pairs,zero,checked
def evaluation(groups,priorities):
 z=collections.Counter()
 for f in groups:
  cs=f["children"]
  z["groups"]+=1
  if not cs:continue
  order=sorted(cs,key=lambda c:(-priorities[c["id"]],c["candidate"]))
  work=0;failed=0
  for c in order:
   work+=c["c"]
   if c["h"]:break
   failed+=c["c"]
  z["work"]+=work;z["failedWork"]+=failed
  pos=[c for c in cs if c["h"]];neg=[c for c in cs if not c["h"]]
  if pos:
   z["positiveGroups"]+=1;z["firstHit1"]+=order[0]["h"];z["positiveWork"]+=work
  else:z["allFailWork"]+=work
  if pos and neg:
   z["mixedGroups"]+=1;z["mixedWork"]+=work
  for a in pos:
   for b in neg:
    z["pnPairs"]+=1;u=priorities[a["id"]];v=priorities[b["id"]]
    z["pnWins"]+=u>v;z["pnTies"]+=u==v
  for a,b in itertools.combinations(pos,2):
   if a["c"]==b["c"]:continue
   lo,hi=sorted((a,b),key=lambda q:q["c"]);u=priorities[lo["id"]];v=priorities[hi["id"]]
   z["ppPairs"]+=1;z["ppWins"]+=u>v;z["ppTies"]+=u==v
 return dict(z)
def run(out):
 meta=json.loads((out/"RESIDUAL_MANIFEST.json").read_text())
 tables={p["id"]:[(tuple(t["scope"]),tuple(map(tuple,t["allowedRows"])))for t in p["tables"]]for p in meta["presentations"]}
 priors={r["id"]:r["priority"]for r in read(out/"residual-symbolic.jsonl.gz")}
 groups=list(read(out/"residual-frontiers.jsonl.gz"))
 scores={};times=collections.defaultdict(list);stats=collections.defaultdict(collections.Counter)
 file=out/"residual-pair-factor-priorities.jsonl.gz"
 with open(file,"wb")as raw,gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0)as gz:
  for g in groups:
   split=g["split"];T=tables[g["presentation"]]
   for ch in g["children"]:
    domains=tuple(bits(x)for x in ch["propagatedDomains"]);rid=ch["id"];assert rid not in scores
    start=time.perf_counter_ns();p,b,c,n,z,checked=score(T,domains,False);dt=time.perf_counter_ns()-start
    # Independent direct union enumeration for first scored child of every presentation (when active overlaps exist); no timing contamination.
    if stats[g["presentation"]]["states"]==0:
     checked=score(T,domains,True)[-1]
    assert abs(b-priors[rid])<1e-10
    scores[rid]=p;times[split].append(dt);stats[split].update(states=1,overlapPairs=n,zeroJointStates=int(z),directUnionChecks=checked);stats[g["presentation"]]["states"]+=1
    gz.write((json.dumps({"id":rid,"priority":p},separators=(",",":"))+"\n").encode())
 assert set(scores)==set(priors)
 def timing(x):
  x=sorted(x);return {"states":len(x),"total_ms":sum(x)/1e6,"median_ms":statistics.median(x)/1e6,"p95_ms":x[int(.95*(len(x)-1))]/1e6}
 report={"method":"S_pair=Σlog p_i + Σ_{i<j sharing unresolved var}(log p_ij−log p_i−log p_j), exact p_ij by overlap contingency join; p_ij=0 yields finite priority floor. No pruning, labels, global completions, learned fitting, or test tuning in scoring. Correlation corrections heuristic over overlapping loops, not joint probability.",
         "scope":"same GAC survivors and complete frontiers; timing excludes common GAC, input parsing, direct independent checks, and evaluation; per-state exact support and pair join computation included",
         "file":file.name,"sha256":hashlib.sha256(file.read_bytes()).hexdigest(),
         "splits":{s:{"stats":dict(stats[s]),"timing":timing(times[s]),"scalar":evaluation([g for g in groups if g["split"]==s],priors),"pair":evaluation([g for g in groups if g["split"]==s],scores)}for s in ("train","validation","test")}}
 (out/"PAIR_FACTOR_MANIFEST.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps(report,indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("out",type=Path);q=a.parse_args();run(q.out)
