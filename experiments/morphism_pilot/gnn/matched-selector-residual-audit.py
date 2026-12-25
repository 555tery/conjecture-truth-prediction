"""Independent plain-enumeration, set-GAC, alias, graph-feature and coverage audit."""
import argparse,collections,functools,gzip,hashlib,itertools,json,math,random
from pathlib import Path
def j(x):return json.dumps(x,separators=(",",":"),ensure_ascii=False)
def H(x):return hashlib.sha256(j(x).encode()).hexdigest()
def read(p):
 with gzip.open(p,"rt")as f:
  for line in f:yield json.loads(line)
def bits(x):return {i for i in range(x.bit_length())if x>>i&1}
def fp(ds,tables):
 # Independent implementation of the specified colored incidence invariant.
 C=[];adj=[]
 def n(c):C.append(c);adj.append(set());return len(C)-1
 def edge(x,y):adj[x].add(y);adj[y].add(x)
 v=[n(("variable",d))for d in ds];Z=[]
 for i,d in enumerate(ds):
  zz=[n(("value",d))for _ in range(d)]
  for z in zz:edge(v[i],z)
  Z.append(zz)
 for scope,allowed in tables:
  q=n(("constraint",len(scope),len(allowed)))
  for i in scope:edge(q,v[i])
  for row in allowed:
   u=n(("allowed-tuple",len(scope)));edge(u,q)
   for i,x in zip(scope,row):edge(u,Z[i][x])
 col=[H(x)for x in C]
 for _ in range(8):col=[H([col[i],sorted(col[k]for k in adj[i])])for i in range(len(adj))]
 return H(sorted(col))
def alias(ds,tables,r):
 order=list(range(len(ds)));r.shuffle(order);inv={old:new for new,old in enumerate(order)}
 values=[]
 for d in ds:
  p=list(range(d));r.shuffle(p);values.append(p)
 out=[]
 for scope,rows in tables:
  perm=list(range(len(scope)));r.shuffle(perm)
  out.append((tuple(inv[scope[i]]for i in perm),tuple(tuple(values[scope[i]][row[i]]for i in perm)for row in reversed(rows))))
 r.shuffle(out);return tuple(ds[i]for i in order),out
def audit(out):
 M=json.loads((out/"RESIDUAL_MANIFEST.json").read_text())
 presentations={p["id"]:p for p in M["presentations"]}
 costs={d["id"]:d for d in read(out/"residual-costs.jsonl.gz")}
 symbolic={d["id"]:d["priority"]for d in read(out/"residual-symbolic.jsonl.gz")}
 groups=collections.defaultdict(list);gids=set()
 for g in read(out/"residual-frontiers.jsonl.gz"):
  assert g["id"]not in gids;gids.add(g["id"]);groups[g["presentation"]].append(g)
 seen_instances=set();seen_components=set();children={};pairs={};local_supports={};domain_counts={}
 rng=random.Random(301147);counts=collections.defaultdict(collections.Counter)
 for pid,p in presentations.items():
  ds=tuple(p["domainSizes"]);tables=[(tuple(q["scope"]),tuple(map(tuple,q["allowedRows"])))for q in p["tables"]]
  fingerprint=fp(ds,tables);assert fingerprint==p["instanceFingerprint"]and fingerprint not in seen_instances;seen_instances.add(fingerprint)
  assert fp(*alias(ds,tables,rng))==fingerprint
  # Reconstruct each ungated component and verify no isomorphic alias across retained reservoirs/splits.
  U=math.prod(ds[i]for i in tables[0][0][1:]);components=[[],[]]
  for scope,rows in tables:
   assert scope[0]==0
   by=[[tuple(q[1:])for q in rows if q[0]==s]for s in (0,1)]
   s=next(s for s in (0,1)if len(by[s])<U)
   assert len(by[1-s])==U
   components[s].append((tuple(i-1 for i in scope[1:]),tuple(by[s])))
  compfps=[fp(ds[1:],c)for c in components];assert set(compfps)==set(p["componentCanonicalFingerprints"])
  for s in compfps:assert s not in seen_components;seen_components.add(s)
  constraints=[(scope,set(rows))for scope,rows in tables]
  # Fully independent direct exhaustive finite assignments, no tensor/propagation.
  valid=[x for x in itertools.product(*(range(d)for d in ds))if all(tuple(x[i]for i in ids)in R for ids,R in constraints)]
  assert len(valid)==p["fullSolutions"]
  @functools.cache
  def gac(dom):
   d=[set(a)for a in dom]
   while True:
    if any(not a for a in d):return None
    changed=False
    for ids,R in constraints:
     sup=[set()for _ in ids]
     for tup in itertools.product(*(sorted(d[i])for i in ids)):
      if tup in R:
       for j,v in enumerate(tup):sup[j].add(v)
     for j,i in enumerate(ids):
      new=d[i]&sup[j]
      if new!=d[i]:d[i]=new;changed=True
    if not changed:return tuple(frozenset(a)for a in d)
  @functools.cache
  def dfs(dom):
   i=next((i for i,q in enumerate(dom)if len(q)>1),None)
   if i is None:return 1,1
   cs=[];c=1
   for v in sorted(dom[i]):
    D=list(dom);D[i]=frozenset([v]);sub=gac(tuple(D));c+=1
    if sub is not None:cs.append(sub)
   for sub in cs:
    h,c2=dfs(sub);c+=c2
    if h:return 1,c
   return 0,c
  root=gac(tuple(frozenset(range(d))for d in ds));assert root is not None
  lookup={tuple(map(tuple,g["parentAssignments"])):g for g in groups[pid]};assert len(lookup)==len(groups[pid]);visited=set()
  cstats=counts[p["split"]]
  def walk(dom,assigned,depth):
   g=lookup[assigned];visited.add(assigned);cstats["parents"]+=1
   assert g["split"]==p["split"]and g["family"]==p["family"]and g["completeSurvivorObserved"]
   assert tuple(bits(x)for x in g["parentDomains"])==tuple(set(x)for x in dom)
   i=next((i for i,q in enumerate(dom)if len(q)>1),None);assert g["nextSymbol"]==i
   if i is None:assert g["terminalWitness"]and not g["children"];return
   survivors={}
   for v in sorted(dom[i]):
    D=list(dom);D[i]=frozenset([v]);sub=gac(tuple(D))
    if sub is not None:survivors[v]=sub
   assert sorted(survivors)==g["soundSurvivorDomain"]and sorted(dom[i])==g["allPropagatedCandidates"]
   assert set(c["candidate"]for c in g["children"])==set(survivors)
   for ch in g["children"]:
    val=ch["candidate"];sub=survivors[val];part=tuple(sorted((*assigned,(i,val))))
    assert tuple(map(tuple,ch["assignments"]))==part
    assert tuple(bits(x)for x in ch["propagatedDomains"])==tuple(set(x)for x in sub)
    h=int(any(all(m[j]==v for j,v in part)for m in valid));h2,c=dfs(sub)
    assert h==h2==ch["label"]==ch["h"]and c==ch["c"]
    rid=ch["id"];assert rid not in children;children[rid]=(pid,h,c,p["split"])
    assert costs[rid]["h"]==h and costs[rid]["c"]==c
    fractions=[]
    for ids,R in constraints:
     possible=math.prod(len(sub[i])for i in ids)
     allowed=sum(t in R for t in itertools.product(*(sorted(sub[i])for i in ids)))
     fractions.append(allowed/possible)
    assert abs(sum(math.log(x)for x in fractions)-symbolic[rid])<1e-10
    local_supports[rid]=fractions;domain_counts[rid]=sum(map(len,sub))
    cstats["states"]+=1;cstats["positive"]+=h;cstats["negative"]+=1-h
    if depth<2:walk(sub,part,depth+1)
   if not assigned:
    assert len(g["children"])==2 and sum(x["h"]for x in g["children"])==1
    a,b=g["children"];assert abs(symbolic[a["id"]]-symbolic[b["id"]])<1e-10
    cstats["rootTies"]+=1;cstats["candidate0Hit"]+=a["h"]
   if p["split"]=="train":
    for a,b in itertools.combinations(g["children"],2):
     delta=b["h"]*a["c"]-a["h"]*b["c"]
     if delta:pairs[g["id"],a["id"],b["id"]]=delta
  walk(root,(),0);assert visited==set(lookup)
  gac.cache_clear();dfs.cache_clear()
  cstats["presentations"]+=1
 assert set(children)==set(costs)==set(symbolic)
 ids=set();hashes=set()
 for d in read(out/"residual-graphs.jsonl.gz"):
  i=d["id"];assert i in children and i not in ids;ids.add(i)
  assert d["label"]==children[i][1]and d["split"]==children[i][3]
  assert all(len(x)==32 and sum(x[16:19])==1 and sum(x[20:25])==1 and all(math.isfinite(z)for z in x)for x in d["nodes"])
  N=len(d["nodes"]);assert all(0<=a<N and 0<=b<N and 0<=r<16 for a,b,r in d["edges"])
  assert sum(x[12] for x in d["nodes"])==domain_counts[i]
  fs=[x[31]for x in d["nodes"]if x[13]]
  assert len(fs)==len(local_supports[i])and all(abs(a-b)<1e-12 for a,b in zip(fs,local_supports[i]))
  ghash=H([d["nodes"],sorted(d["edges"])]);assert ghash not in hashes;hashes.add(ghash)
 assert ids==set(children)
 seen=set()
 for x in read(out/"residual-train-regret.jsonl.gz"):
  k=(x["frontierId"],x["leftId"],x["rightId"]);assert k in pairs and k not in seen;seen.add(k)
  assert x["delta"]==pairs[k]and children[x["leftId"]][3]==children[x["rightId"]][3]=="train"
 assert seen==set(pairs)
 report={"counts":{k:dict(v)for k,v in counts.items()},"uniqueInstances":len(seen_instances),"uniqueComponents":len(seen_components),"uniqueGraphPayloads":len(hashes),"trainRegretPairs":len(seen),"allAliasesReplay":"exact invariant match after variable/value/argument/constraint permutation for every retained instance; equal fingerprints rejected globally",
         "sourceScope":"No old heldout files read. New selector-gated arity4 extensional CSP tables differ structurally from earlier term-equation families and fixed marked relational list/NAE task. Three splits disjoint by predicate-table cardinality/domain semantics, but shared gating architecture disclosed.",
         "scope":"Independent direct complete membership enumeration, set-domain GAC, fixed eager DFS and symbolic fractions; all labels/costs/coverage and graph derived features checked without generator import"}
 (out/"INDEPENDENT_RESIDUAL_AUDIT.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps(report,indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("out",type=Path);q=a.parse_args();audit(q.out)
