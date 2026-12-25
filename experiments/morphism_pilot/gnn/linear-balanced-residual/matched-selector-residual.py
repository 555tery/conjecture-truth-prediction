"""Fresh, exact selector-gated CSP residual ranking benchmark. No old heldout dependency."""
import argparse,collections,functools,gzip,hashlib,itertools,json,math,random
from pathlib import Path
import numpy as np
SEED=0x5EEDB123
CATALOG=(("residual-cnf3","train",2,8,32,7,60),
         ("residual-extensional3","validation",3,6,8,12,30),
         ("residual-exactone3","test",2,9,8,3,30))
DEPTH=2
def j(v):return json.dumps(v,separators=(",",":"),ensure_ascii=False)
def H(v):return hashlib.sha256(j(v).encode()).hexdigest()
def sha(p):
 h=hashlib.sha256()
 with open(p,"rb")as f:
  for b in iter(lambda:f.read(1<<20),b""):h.update(b)
 return h.hexdigest()
def bits(x):return [i for i in range(x.bit_length()) if x>>i&1]
def write(gz,x):gz.write((j(x)+"\n").encode())
@functools.cache
def tuples(ds):return tuple(itertools.product(*(range(d)for d in ds)))
def component(family,d,n,m,k,r):
 table=[]
 universe=tuples((d,d,d))
 seen=set()
 while len(table)<m:
  scope=tuple(sorted(r.sample(range(n),3)))
  if family=="residual-cnf3":
   bad=tuple(r.randrange(2)for _ in range(3));allowed=tuple(x for x in universe if x!=bad)
  elif family=="residual-exactone3":
   signs=tuple(r.randrange(2)for _ in range(3));allowed=tuple(x for x in universe if sum(x[i]^signs[i]for i in range(3))==1)
  elif family=="residual-extensional3":
   allowed=tuple(sorted(r.sample(universe,k)))
   if any(len({x[i]for x in allowed})!=d for i in range(3)):continue
  else:raise ValueError(family)
  key=(scope,allowed)
  if key in seen:continue
  seen.add(key);table.append(key)
 return tuple(sorted(table))
def exact_tensor(ds,tables):
 # Independent direct all-complete-assignment oracle, no propagation/search.
 valid=np.ones(ds,dtype=bool)
 for scope,allowed in tables:
  arr=np.zeros(tuple(ds[i]for i in scope),dtype=bool)
  for row in allowed:arr[row]=True
  # Scope always sorted in generator; generic adapter accepts arbitrary order.
  order=sorted(range(len(scope)),key=lambda i:scope[i]);ss=[scope[i]for i in order]
  if order!=list(range(len(scope))):arr=arr.transpose(order)
  shape=[1]*len(ds)
  for i in ss:shape[i]=ds[i]
  valid &= arr.reshape(shape)
 return valid
def fingerprint(ds,tables):
 # Colored incidence graph invariant under independent value permutations, variable renaming,
 # argument reorder, constraint permutation. Equal WL signatures conservatively rejected.
 colors=[];adj=[]
 def n(c):colors.append(c);adj.append([]);return len(colors)-1
 def e(a,b):adj[a].append(b);adj[b].append(a)
 V=[n(("variable",d))for d in ds];Z=[]
 for i,d in enumerate(ds):
  zz=[n(("value",d))for _ in range(d)]
  for z in zz:e(V[i],z)
  Z.append(zz)
 for scope,allowed in tables:
  q=n(("constraint",len(scope),len(allowed)))
  for i in scope:e(q,V[i])
  for row in allowed:
   u=n(("allowed-tuple",len(scope)));e(q,u)
   for i,x in zip(scope,row):e(u,Z[i][x])
 col=[H(x)for x in colors]
 for _ in range(8):col=[H([col[i],sorted(col[k]for k in adj[i])])for i in range(len(adj))]
 return H(sorted(col))
def alias(ds,tables,r):
 order=list(range(len(ds)));r.shuffle(order);inv={old:new for new,old in enumerate(order)}
 values=[]
 for d in ds:
  p=list(range(d));r.shuffle(p);values.append(p)
 new=[]
 for scope,allowed in tables:
  nextscope=[inv[i]for i in scope];idx=list(range(len(scope)));r.shuffle(idx)
  new.append((tuple(nextscope[j]for j in idx),tuple(tuple(values[scope[j]][row[j]]for j in idx)for row in reversed(allowed))))
 r.shuffle(new)
 return tuple(ds[i]for i in order),tuple(new)
def gated(a,b,d,n):
 # Variable 0 selector, core vars 1..n. s=0 activates A; s=1 activates B.
 # Inactive branch table admits all core tuples. Same width/count profiles => exact slack tie after selector fixed.
 ds=(2,)+(d,)*n;U=tuples((d,d,d));alltables=[]
 for s,network in enumerate((a,b)):
  for scope,allowed in network:
   rows=tuple(sorted([(s,*x)for x in allowed]+[(1-s,*x)for x in U]))
   alltables.append(((0,*(i+1 for i in scope)),rows))
 return ds,tuple(sorted(alltables))
def compile_tables(tables):return [(tuple(scope),np.asarray(rows,dtype=np.int32))for scope,rows in tables]
def solver(ds,compiled):
 initial=tuple((1<<d)-1 for d in ds)
 @functools.cache
 def gac(dom):
  d=list(dom);probes=0
  if not all(d):return None,probes
  change=True
  while change:
   change=False
   for ids,rows in compiled:
    probes+=1;ok=np.ones(len(rows),dtype=bool)
    for j,i in enumerate(ids):ok &= ((d[i]>>rows[:,j])&1)!=0
    if not ok.any():return None,probes
    good=rows[ok]
    for j,i in enumerate(ids):
     support=int(np.bitwise_or.reduce(1<<good[:,j]));v=d[i]&support
     if not v:return None,probes
     if v!=d[i]:d[i]=v;change=True
  return tuple(d),probes
 @functools.cache
 def dfs(d):
  i=next((i for i,x in enumerate(d)if x.bit_count()>1),None)
  if i is None:return 1,1,0,0
  children=[];calls=probes=0;exp=1
  for v in bits(d[i]):
   q,p=gac(d[:i]+(1<<v,)+d[i+1:]);calls+=1;probes+=p
   if q is not None:children.append(q)
  for q in children:
   h,e,c,p=dfs(q);exp+=e;calls+=c;probes+=p
   if h:return 1,exp,calls,probes
  return 0,exp,calls,probes
 @functools.cache
 def support_fractions(d):
  fs=[]
  for ids,rows in compiled:
   ok=np.ones(len(rows),dtype=bool)
   for j,i in enumerate(ids):ok &= ((d[i]>>rows[:,j])&1)!=0
   num=int(ok.sum());den=math.prod(d[i].bit_count()for i in ids)
   assert 0<num<=den;fs.append(num/den)
  return tuple(fs)
 return initial,gac,dfs,support_fractions
def graph(ds,tables,partial,propagated,fractions):
 nodes=[];edges=[]
 def N(tag,role,ar=0,extra=(),scalar=None):
  x=[0.]*32;x[tag]=1.;x[16+role]=1.;x[20+min(4,ar)]=1.
  for i in extra:x[i]=1.
  if scalar is not None:x[31]=float(scalar)
  nodes.append(x);return len(nodes)-1
 def e(a,b,r):edges.append([a,b,r])
 # Source unknown assignment symbols. Target complete finite extensional truth tables.
 S=N(0,0);T=N(0,1,0,(31,)) # closed world
 sorts={};vals={}
 for d in sorted(set(ds)):
  q=N(1,1);e(T,q,0);sorts[d]=q
  zz=[N(10,1)for _ in range(d)]
  for u in zz:e(T,u,1);e(u,q,13)
  vals[d]=zz
 vars=[]
 for d in ds:
  q=N(2,0,0);e(S,q,1);e(q,sorts[d],13);vars.append(q)
 rels={};constraint_nodes=[]
 for scope,allowed in tables:
  signature=tuple(ds[i]for i in scope);key=(signature,allowed)
  if key not in rels:
   sym=N(2,1,len(scope));e(T,sym,1);rels[key]=sym
   for row in allowed:
    fact=N(11,1,len(scope));e(T,fact,2);e(fact,sym,5)
    for i,x in enumerate(row):e(fact,vals[signature[i]][x],6+i)
  app=N(4,0,len(scope));e(S,app,2);e(app,rels[key],5)
  for j,i in enumerate(scope):e(app,vars[i],6+j)
  constraint_nodes.append(app)
 # Explicit partial mappings only; GAC options and local support fractions are derived preverification state, not labels.
 for i,v in partial:
  q=N(6,2);e(q,vars[i],11);e(q,vals[ds[i]][v],12)
 for i,mask in enumerate(propagated):
  for v in bits(mask):
   q=N(12,2);e(q,vars[i],11);e(q,vals[ds[i]][v],12)
 for app,f in zip(constraint_nodes,fractions):
  q=N(13,2,scalar=f);e(q,app,11)
 return {"nodes":nodes,"edges":edges}
def independent_valid(ds,tables):
 # Independent all-complete finite candidate assignments, direct membership in relation tuples.
 # Restrict only on fully assigned constraints; no GAC or tensor broadcasting.
 indexed=collections.defaultdict(list)
 for scope,allowed in tables:indexed[max(scope)].append((scope,set(allowed)))
 m=[];valid=[]
 def rec(i):
  if i==len(ds):valid.append(tuple(m));return
  for v in range(ds[i]):
   m.append(v)
   if all(tuple(m[x]for x in scope)in allowed for scope,allowed in indexed[i]):rec(i+1)
   m.pop()
 rec(0);return valid
def run(out):
 from contextlib import ExitStack
 out.mkdir(parents=True,exist_ok=True)
 rng=random.Random(SEED);fingerprints=set();component_seen=set();meta=[];totals=collections.defaultdict(collections.Counter)
 files={k:out/("residual-"+k+".jsonl.gz")for k in ("graphs","frontiers","costs","symbolic","train-regret")}
 def open_gzip(stack,p):
  raw=stack.enter_context(open(p,"wb"));return stack.enter_context(gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0))
 with ExitStack()as stack:
  gz,fz,cz,sz,rz=[open_gzip(stack,files[k])for k in ("graphs","frontiers","costs","symbolic","train-regret")]
  for family,split,d,n,m,k,count in CATALOG:
   stat=totals[split];pools={0:[],1:[]};attempts=0
   # Component selection by exact sat/unsat label constructs matched instances; no branch/group sampling by labels.
   while min(map(len,pools.values()))<count:
    attempts+=1
    if attempts>20000:raise RuntimeError("component reservoir insufficient")
    net=component(family,d,n,m,k,rng)
    sig=fingerprint((d,)*n,net)
    if sig in component_seen:stat["componentAliasesRejected"]+=1;continue
    component_seen.add(sig)
    oracle=exact_tensor((d,)*n,net);h=int(oracle.any())
    for _,rows in net:
     assert len(rows)==k and all(len({x[i]for x in rows})==d for i in range(3))
    if len(pools[h])<count:pools[h].append((sig,net,int(oracle.sum())))
    else:stat["componentOverflow"]+=1
   stat["componentAttempts"]=attempts;stat["pairedComponents"]=2*count
   print("reservoir",family,attempts,flush=True)
   for i,((sig0,dead,_),(sig1,live,nsol))in enumerate(zip(pools[0],pools[1])):
    # Exactly balanced orientation by parity, shuffled order independently from semantics below.
    orientation=(i+(SEED&1))%2
    a,b=(live,dead)if orientation==0 else(dead,live)
    ds,tables=gated(a,b,d,n);sig=fingerprint(ds,tables);assert sig not in fingerprints;fingerprints.add(sig)
    if i==0:
     aa,tt=alias(ds,tables,rng);assert fingerprint(aa,tt)==sig
    pid="RES-"+family+"-"+str(i).zfill(3)
    valid=exact_tensor(ds,tables)
    assert int(valid.sum())==nsol
    proof=independent_valid(ds,tables);assert len(proof)==nsol
    assert {tuple(row)for row in np.argwhere(valid)}==set(proof)
    compiled=compile_tables(tables);initial,gac,dfs,support=solver(ds,compiled);root,_=gac(initial)
    assert root is not None and root[0]==3
    rootscore=[]
    for val in (0,1):
     sub,_=gac((1<<val,)+root[1:]);assert sub is not None and sub[1:]==root[1:]
     rootscore.append(sum(math.log(x)for x in support(sub)))
    assert abs(rootscore[0]-rootscore[1])<1e-10
    pstat=collections.Counter();stateidx=0;parents=[]
    def walk(dom,assigned,depth):
     nonlocal stateidx
     pstat["parents"]+=1;i0=next((q for q,x in enumerate(dom)if x.bit_count()>1),None)
     gid="RES-FRONTIER-"+H([pid,assigned,i0])
     if i0 is None:
      pstat["terminalParents"]+=1
      write(fz,{"id":gid,"presentation":pid,"family":family,"broadGroup":family,"split":split,"splits":{"residual-v1":split},"parentAssignments":assigned,"parentDomains":dom,"nextSymbol":None,"terminalWitness":True,"domainSize":0,"soundSurvivorDomain":[],"completeSurvivorObserved":True,"children":[],"observedPositiveSurvivors":0,"observedNegativeSurvivors":0,"positiveNegativePairs":0})
      return
     children=[];rows=[]
     for cand in bits(dom[i0]):
      sub,p=gac(dom[:i0]+(1<<cand,)+dom[i0+1:])
      if sub is None:continue
      h,e,c,probes=dfs(sub);part=tuple(sorted((*assigned,(i0,cand))))
      exact=int(any(all(m0[q]==v for q,v in part)for m0 in proof))
      assert h==exact==int(valid[np.ix_(*(bits(x)for x in sub))].any())
      fs=support(sub);priority=sum(math.log(x)for x in fs);rid=pid+"-S"+str(stateidx).zfill(4);stateidx+=1
      write(gz,{"id":rid,"family":family,"split":split,**graph(ds,tables,part,sub,fs),"label":h})
      cost=e+c
      write(cz,{"id":rid,"presentation":pid,"family":family,"broadGroup":family,"split":split,"splits":{"residual-v1":split},"h":h,"c":cost,"expansions":e,"childGacCalls":c,"childLocalTableProbes":probes,"firstWitnessCost":cost if h else None,"failedExhaustCost":cost if not h else None,"survivesLocalFilter":True})
      write(sz,{"id":rid,"priority":priority})
      rows.append({"id":rid,"candidate":cand,"h":h,"c":cost,"label":h,"survivesLocalFilter":True,"assignments":part,"propagatedDomains":sub})
      children.append((sub,part));pstat["graphs"]+=1;pstat["positive"]+=h;pstat["negative"]+=1-h
     pos=sum(q["h"]for q in rows);neg=len(rows)-pos
     pstat["groups"]+=1;pstat["mixed"]+=bool(pos and neg);pstat["allPositive"]+=bool(pos and not neg);pstat["allNegative"]+=bool(neg and not pos);pstat["empty"]+=not rows;pstat["singleton"]+=len(rows)==1
     pstat["positiveNegativePairs"]+=pos*neg
     write(fz,{"id":gid,"presentation":pid,"family":family,"broadGroup":family,"split":split,"splits":{"residual-v1":split},"parentAssignments":assigned,"parentDomains":dom,"nextSymbol":i0,"terminalWitness":False,"domainSize":ds[i0],"allPropagatedCandidates":bits(dom[i0]),"soundSurvivorDomain":[q["candidate"]for q in rows],"completeSurvivorObserved":True,"children":rows,"observedPositiveSurvivors":pos,"observedNegativeSurvivors":neg,"positiveNegativePairs":pos*neg})
     if split=="train":
      for left,right in itertools.combinations(rows,2):
       delta=right["h"]*left["c"]-left["h"]*right["c"]
       if not delta:continue
       write(rz,{"frontierId":gid,"presentation":pid,"family":family,"broadGroup":family,"leftId":left["id"],"rightId":right["id"],"leftCandidate":left["candidate"],"rightCandidate":right["candidate"],"leftH":left["h"],"rightH":right["h"],"leftC":left["c"],"rightC":right["c"],"delta":delta,"preferred":"right"if delta>0 else"left","weight":abs(delta),"completeSurvivorObserved":True});pstat["trainRegretPairs"]+=1
     if not assigned:
      assert len(rows)==2 and pos==1 and neg==1
      # identical GAC slack at selector branch, not model/tuning based.
      pstat["rootMixedTies"]+=1
      pstat["grammarRootWork"]+=sum(x["c"]for x in rows[:next(i for i,x in enumerate(rows)if x["h"])+1])
      pstat["successfulRootChildWork"]+=next(x["c"]for x in rows if x["h"])
     if depth<DEPTH:
      for sub,part in children:walk(sub,part,depth+1)
    walk(root,(),0);pstat["presentations"]=1;pstat["fullAssignments"]=math.prod(ds)
    stat.update(pstat)
    meta.append({"id":pid,"family":family,"broadGroup":family,"split":split,"domainSizes":ds,"tables":[{"scope":scope,"allowedRows":rows}for scope,rows in tables],"componentCanonicalFingerprints":[sig0,sig1],"instanceFingerprint":sig,"rootSlackTie":True,"fullSolutions":nsol,"stats":dict(pstat)})
    gac.cache_clear();dfs.cache_clear();support.cache_clear()
   print("done",family,dict(stat),flush=True)
 report={"version":"matched-selector-csp-residual-v1","seed":SEED,"predeclaredCatalog":CATALOG,"depth":DEPTH,
         "scope":"Actual finite extensional CSP assignment states, constructed matched-local-profile selector pairs; not universal theory interpretations. No old 40-root or coupled/Burnside corpus read or modified.",
         "pairSelection":"Unique random component networks collected into exact satisfiable/unsatisfiable reservoirs independently of any model; same n,m,arity,allowed tuple counts and full coordinate projections. Pair one of each; exactly balanced selector orientation by parity. Label-dependent matching disclosed; all structurally selected sibling values emitted regardless of outcomes.",
         "canonicalization":"8-round colored incidence WL invariant with conservative rejection of equal fingerprints across every component/pair and split. Encodes variable+value ports, table constraints, allowed tuples, so invariant to variable/value/argument/constraint reorder; random alias replay one instance per family. No full semantic equivalence claim.",
         "labels":"direct exhaustive complete assignment tensor, independent plain fully assigned membership enumeration, exact GAC DFS for all observed states cross-checked",
         "filter":"exact generalized arc consistency fixed point over all allowed extension rows",
         "cost":"least unresolved nonsingleton selector/core variable, eager GAC check every propagated-domain candidate, ascending DFS stop first witness/exhaustion; c=expansions+child GAC calls",
         "symbolic":"sum log(local allowed tuple / propagated-domain product) across constraints; exact root slack tie guaranteed; no global completion count",
         "graphFeatures":"32 feature channels, roles16..18, typed edges0..15. Source variables/applications, target finite relation tables and value nodes. Tags10 values,11 allowed-tuple facts,12 GAC domain options,13 local support fraction nodes; feature31 continuous support fraction on tag13. Explicit partial assignment nodes. No h/c/solution labels in graph features.",
         "splitPolicy":"full constraint-family disjoint CNF train / extensional validation / signed cardinality test; shared selector gating architecture disclosed, not complete mathematical semantic independence; do not merge with old heldout",
         "counts":{q:dict(s)for q,s in totals.items()},"files":{p.name:sha(p)for p in files.values()},"presentations":meta}
 (out/"RESIDUAL_MANIFEST.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({k:v for k,v in report.items()if k!="presentations"},indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("out",type=Path);q=a.parse_args();run(q.out)
