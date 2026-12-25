"""Complete fresh marked relational list-CSP evaluation; no trained model or old-family data."""
import argparse,collections,functools,gzip,hashlib,itertools,json,math,random
from pathlib import Path
import numpy as np
SEED=0x5EEDC017
VERSION="fresh-marked-relational-list-gac-v2"
MAX_PARENT_DEPTH=2

def j(x):return json.dumps(x,separators=(",",":"),ensure_ascii=False)
def digest(x):return hashlib.sha256(j(x).encode()).hexdigest()
def sha(p):
 h=hashlib.sha256()
 with open(p,"rb")as f:
  for b in iter(lambda:f.read(1<<20),b""):h.update(b)
 return h.hexdigest()
def bits(x):return [i for i in range(x.bit_length()) if x>>i&1]
def edges_cycle(n):return [tuple(sorted((i,(i+1)%n))) for i in range(n)]
def edges_clique(n):return list(itertools.combinations(range(n),2))
FANO=((0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5))
def core_catalog():
 # (name, core vertex count, binary edges, ternary edges, chromatic lower bound target list size)
 for n in (3,5,7):yield ("odd-cycle-"+str(n),n,edges_cycle(n),[],3)
 for n in (4,5):yield ("clique-"+str(n),n,edges_clique(n),[],n)
 n=6;yield ("odd-wheel-5",n,edges_cycle(5)+[(i,5) for i in range(5)],[],4)
 yield ("fano",7,[],list(FANO),3)
 for n in (5,6,7):yield ("complete-3-hypergraph-"+str(n),n,[],list(itertools.combinations(range(n),3)),(n+1)//2)
def gadget_catalog():
 # Predeclared 4 constructions per core; duplicate isomorphism classes discarded *before* labels.
 for name,n,E,H,k in core_catalog():
  arity=3 if H else 2
  # Interior color removes one core color; outside color leaves the full chromatic domain.
  L=[tuple(range(k)) for _ in range(n)]+[(0,k)]
  yield (name+"-single",arity,L,E+[(i,n) for i in range(n)],H)
  # Several inside/outside values, complete candidate domain contains both successes and exhaustions.
  L=[tuple(range(k)) for _ in range(n)]+[(0,1,k,k+1)]
  yield (name+"-wide",arity,L,E+[(i,n) for i in range(n)],H)
  # Two selectors with shared exterior values and disjointness between selectors.
  L=[tuple(range(k)) for _ in range(n)]+[(0,k,k+1),(1,k,k+1)]
  yield (name+"-dual",arity,L,E+[(i,s) for i in range(n) for s in (n,n+1)]+[(n,n+1)],H)
  # Threshold: one inside selector leaves chromatic capacity; two distinct inside choices exhaust it.
  L=[tuple(range(k+1)) for _ in range(n)]+[(0,k+1),(1,k+2)]
  yield (name+"-threshold",arity,L,E+[(i,s) for i in range(n) for s in (n,n+1)],H)

def canonical_source(L,E,H):
 # Exact variable and marker renaming, unordered constraint endpoints and axioms.
 # Vertex invariants prune only permutations impossible under isomorphism.
 n=len(L);colors=sorted(set(itertools.chain.from_iterable(L)))
 E=tuple(sorted(set(tuple(sorted(x)) for x in E)));H=tuple(sorted(set(tuple(sorted(x)) for x in H)))
 degree=[(sum(i in e for e in E),sum(i in h for h in H)) for i in range(n)]
 profiles=[]
 for i in range(n):
  neighbor=tuple(sorted((len(L[x]),degree[x]) for e in E if i in e for x in e if x!=i))
  hyper=tuple(sorted(tuple(sorted((len(L[x]),degree[x]) for x in h if x!=i)) for h in H if i in h))
  profiles.append((-degree[i][0],-degree[i][1],len(L[i]),neighbor,hyper))
 groups=[tuple(i for i,p in enumerate(profiles) if p==v) for v in sorted(set(profiles))]
 best=None
 for order0 in itertools.product(*(itertools.permutations(g) for g in groups)):
  order=tuple(itertools.chain.from_iterable(order0));idx={old:new for new,old in enumerate(order)}
  # For fixed variable order, canonical color labels by incidence columns in ordered lists.
  columns=[(tuple(int(c in L[i]) for i in order),c) for c in colors]
  columns.sort();color_map={c:j for j,(_,c) in enumerate(columns)}
  lists=tuple(tuple(sorted(color_map[c] for c in L[i])) for i in order)
  ee=tuple(sorted(tuple(sorted(idx[i] for i in x)) for x in E))
  hh=tuple(sorted(tuple(sorted(idx[i] for i in x)) for x in H))
  key=(lists,ee,hh)
  if best is None or key<best:best=key
 return best

def alias_replay(L,E,H,r):
 n=len(L);vs=list(range(n));r.shuffle(vs)
 colors=sorted(set(itertools.chain.from_iterable(L)));per=list(colors);r.shuffle(per);mapping=dict(zip(colors,per))
 LL=[None]*n
 for i in range(n):LL[vs[i]]=tuple(mapping[c] for c in reversed(L[i]))
 EE=[tuple(vs[i] for i in reversed(e)) for e in reversed(E)]
 HH=[tuple(vs[i] for i in reversed(h)) for h in reversed(H)]
 return canonical_source(LL,EE,HH)

@functools.cache
def target_for(arity,K):
 # Fixed nonempty disjoint unordered edge/hyperedge relations. No inverses, composition, or algebra operations.
 r=random.Random(SEED+arity*100+K)
 n=2
 while math.comb(n,arity)<K:n+=1
 # Additional element gives richer relational structure without exceeding n<=6.
 n=min(6,n+1)
 combos=list(itertools.combinations(range(n),arity));r.shuffle(combos)
 buckets=[[]for _ in range(K)]
 for i,t in enumerate(combos):buckets[i%K].append(t)
 # Canonical target under all domain permutations and primitive renaming. All relations symmetric so argument permutations irrelevant.
 best=None
 for p in itertools.permutations(range(n)):
  normalized=tuple(sorted(tuple(sorted(tuple(sorted(p[v] for v in t)) for t in bucket)) for bucket in buckets))
  if best is None or normalized<best:best=normalized
 masks=[]
 for bucket in best:
  rows=tuple(sorted(set(t for u in bucket for t in itertools.permutations(u))))
  masks.append(rows)
 assert len(masks)==K and all(masks)
 assert sum(map(len,masks))==len(set(itertools.chain.from_iterable(masks)))
 # Each relation contains only distinct tuples and every argument position is essential.
 for R in masks:
  for t in R:
   for i in range(arity):assert t[:i]+(t[(i+1)%arity],)+t[i+1:] not in R
 return n,tuple(masks),digest([arity,n,best])

def constraints(L,E,H,K,masks):
 # Independent direct finite relational semantics vs list/inequality/NAE combinatorial constraints.
 sets=tuple(set(R) for R in masks);tables=[];checked=0
 for i,D in enumerate(L):
  allowed=np.array([any(sets[a]==sets[b] for b in D) for a in range(K)],dtype=bool)
  assert np.array_equal(allowed,np.array([a in D for a in range(K)]))
  tables.append(((i,),allowed,np.argwhere(allowed).astype(np.int32)));checked+=K
 for t in E:
  a=np.zeros((K,K),dtype=bool)
  for x,y in itertools.product(range(K),repeat=2):a[x,y]=not bool(sets[x]&sets[y])
  assert np.array_equal(a,~np.eye(K,dtype=bool))
  tables.append((t,a,np.argwhere(a).astype(np.int32)));checked+=K*K
 for t in H:
  a=np.zeros((K,K,K),dtype=bool)
  for x,y,z in itertools.product(range(K),repeat=3):a[x,y,z]=not bool(sets[x]&sets[y]&sets[z])
  b=np.ones_like(a)
  for x in range(K):b[x,x,x]=False
  assert np.array_equal(a,b)
  tables.append((t,a,np.argwhere(a).astype(np.int32)));checked+=K**3
 return tables,checked

def exact_complete(tables,n,K):
 # Complete assignment tensor, direct relational semantics; independent of propagation and traversal.
 valid=np.ones((K,)*n,dtype=bool)
 for ids,tab,rows in tables:
  shape=[1]*n
  for i in ids:shape[i]=K
  valid &= tab.reshape(shape)
 return valid

def gac_solver(tables,n,K):
 initial=((1<<K)-1,)*n
 @functools.cache
 def gac(dom):
  d=list(dom);probes=0
  if not all(d):return None,probes
  change=True
  while change:
   change=False
   for ids,_,rows in tables:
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
  i=next((i for i,x in enumerate(d) if x.bit_count()>1),None)
  if i is None:return (1,1,0,0)
  children=[];calls=probes=0;exp=1
  for v in bits(d[i]):
   q,p=gac(d[:i]+(1<<v,)+d[i+1:]);calls+=1;probes+=p
   if q is not None:children.append(q)
  for q in children:
   h,e,c,p=dfs(q);exp+=e;calls+=c;probes+=p
   if h:return 1,exp,calls,probes
  return 0,exp,calls,probes
 def literal(d):
  # No memoized DFS; record exactly the same policy's work independently for sampled checks.
  i=next((j for j,x in enumerate(d) if x.bit_count()>1),None)
  if i is None:return 1,1,0,0
  q=[];calls=probes=0;exp=1
  for v in bits(d[i]):
   u=list(d);u[i]=1<<v;y,p=gac(tuple(u));calls+=1;probes+=p
   if y is not None:q.append(y)
  for y in q:
   h,e,c,p=literal(y);exp+=e;calls+=c;probes+=p
   if h:return 1,exp,calls,probes
  return 0,exp,calls,probes
 def symbolic(d):
  # Predeclared local independent-support log fractions in propagated domains, label/cost-free.
  score=0.
  for ids,_,rows in tables:
   ok=np.ones(len(rows),dtype=bool)
   for j,i in enumerate(ids):ok &= ((d[i]>>rows[:,j])&1)!=0
   num=int(ok.sum());den=math.prod(d[i].bit_count() for i in ids)
   assert num>0 and den>=num
   score+=math.log(num/den)
  return score
 return initial,gac,dfs,literal,symbolic

def graph_record(arity,n,K,masks,L,E,H,assignments):
 nodes=[];edges=[]
 def N(tag,side,ar=0,extra=()):
  f=[0]*32;f[tag]=1;f[16+side]=1;f[20+min(4,ar)]=1
  for i in extra:f[i]=1
  nodes.append(f);return len(nodes)-1
 def e(s,t,r):edges.append([s,t,r])
 def theory(side,finite=False):
  root=N(0,side,0,(31,)if finite else());sort=N(1,side);e(root,sort,0)
  return root,sort
 S,ss=theory(0);D,ds=theory(1,True)
 src=[N(2,0,arity)for _ in L];mark=[N(2,0,arity)for _ in range(K)];dst=[N(2,1,arity)for _ in range(K)]
 for q in src+mark:e(S,q,1);e(q,ss,13)
 for q in dst:e(D,q,1);e(q,ds,13)
 elems=[]
 for i in range(n):
  q=N(10,1);e(D,q,1);e(q,ds,13);elems.append(q)
 for i,R in enumerate(masks):
  for t in R:
   q=N(11,1,arity);e(D,q,2);e(q,dst[i],5)
   for k,v in enumerate(t):e(q,elems[v],6+k)
 codes={"not":25,"and":26,"or":27,"iff":28}
 def connective(op,children):
  q=N(9,0,len(children),(codes[op],))
  for j,u in enumerate(children):e(q,u,6+min(j,3))
  return q
 def variable_scope():
  b=N(8,0,arity,(25,)) # universal
  vs=[N(5,0,0,(25+i,))for i in range(arity)]
  for u in vs:e(u,b,10);e(u,ss,13)
  return b,vs
 def atom(sym,vs,side=0):
  q=N(4,side,arity);e(q,sym,5)
  for i,x in enumerate(vs):e(q,x,6+i)
  return q
 # List constraints: disjunction of extensional predicate equalities, each equality universal over the tuple.
 for i,D0 in enumerate(L):
  a=N(3,0);e(S,a,2);clauses=[]
  for c in D0:
   b,vs=variable_scope();l=atom(src[i],vs);r=atom(mark[c],vs);e(b,connective("iff",[l,r]),6);clauses.append(b)
  # Disjunction may have up to 6 clauses; fold binary to keep ordered edge arity bounded.
  q=clauses[0]
  for child in clauses[1:]:q=connective("or",[q,child])
  e(a,q,3)
 for t in E+H:
  a=N(3,0);e(S,a,2);b,vs=variable_scope();e(a,b,3)
  q=connective("and",[atom(src[i],vs)for i in t]);e(b,connective("not",[q]),6)
 # Fixed sort and marked relations mapped, explicit known partial correspondence.
 q=N(6,2);e(q,ss,11);e(q,ds,12)
 for source,target in zip(mark,dst):
  q=N(6,2);e(q,source,11);e(q,target,12)
 for i,c in assignments:
  q=N(6,2);e(q,src[i],11);b=N(7,2,arity);e(q,b,12)
  vs=[N(5,2,0,(25+j,))for j in range(arity)]
  for u in vs:e(u,b,10);e(b,u,15);e(u,ds,13)
  e(b,atom(dst[c],vs,2),6)
 return {"nodes":nodes,"edges":edges}

def check_existing(base):
 answer={}
 for name in ("equational","category","constructor"):
  p=base/(name+"-graphs-metadata.json");d=json.loads(p.read_text());count=0
  def oldterm(t):
   assert t[0] in ("a","v","k")
   if t[0]=="a":
    for w in t[2:]:oldterm(w)
  for p0 in d["problems"]:
   for q in p0["sourceAxioms"]:
    l,r=(q if isinstance(q,list) else [q["lhs"],q["rhs"]]);oldterm(l);oldterm(r);count+=1
  answer[name]={"sha256":sha(p),"presentations":len(d["problems"]),"equations":count,"invariant":"old term-equality; new marked quantified relation constraints. Predicate/function kind and binders invariant under permutations; therefore no syntactic alias cross-match."}
 return answer
def open_gzip(path,stack):
 from contextlib import ExitStack
 raw=stack.enter_context(open(path,"wb"));return stack.enter_context(gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0))
def write(gz,x):gz.write((j(x)+"\n").encode())
def run(base,out):
 from contextlib import ExitStack
 out.mkdir(parents=True,exist_ok=True)
 existing=check_existing(base);rng=random.Random(SEED);seen=set();meta=[];totals=collections.Counter();families=collections.defaultdict(collections.Counter)
 files={k:out/("fresh-list-"+k+".jsonl.gz")for k in ("graphs","frontiers","costs","symbolic")}
 with ExitStack()as stack:
  gz,fz,cz,sz=[open_gzip(files[k],stack) for k in ("graphs","frontiers","costs","symbolic")]
  for gadget,arity,L,E,H in gadget_catalog():
   source=canonical_source(L,E,H);assert source==alias_replay(L,E,H,rng)
   assert source==canonical_source(*source)
   key=(arity,source)
   if key in seen:totals["aliasesRemovedBeforeLabels"]+=1;continue
   seen.add(key);L,E,H=source;K=max(itertools.chain.from_iterable(L))+1;nvars=len(L)
   n,masks,targethash=target_for(arity,K)
   tables,checks=constraints(L,E,H,K,masks);valid=exact_complete(tables,nvars,K)
   initial,gac,dfs,literal,symbolic=gac_solver(tables,nvars,K);root,_=gac(initial)
   family="finite-marked-relational-graph-list" if arity==2 else "finite-marked-relational-hypergraph-list"
   pid="FRESH-LIST-"+digest([arity,source,targethash])[:20]
   stat=collections.Counter(presentations=1,fullAssignments=K**nvars,localTuplesAudited=checks)
   ix=0;audited=set()
   def h_oracle(d):return int(valid[np.ix_(*(bits(x) for x in d))].any())
   def walk(d,parent,depth):
    nonlocal ix
    stat["parentsConsidered"]+=1
    i=next((i for i,x in enumerate(d) if x.bit_count()>1),None)
    gid="FRESH-LIST-FRONTIER-"+digest([pid,parent,i])
    if i is None:
     assert h_oracle(d)==1;stat["forcedTerminalParents"]+=1
     write(fz,{"id":gid,"presentation":pid,"family":family,"broadGroup":"finite-relational-structures","split":"test",
               "parentAssignments":parent,"nextSymbol":None,"terminalWitness":True,"domainSize":K,"soundSurvivorDomain":[],
               "completeSurvivorObserved":True,"children":[],"observedPositiveSurvivors":0,"observedNegativeSurvivors":0,
               "mixedSurvivors":False,"positiveNegativePairs":0})
     return
    children=[];rows=[]
    for val in bits(d[i]):
     q,p=gac(d[:i]+(1<<val,)+d[i+1:]);stat["candidateGacChecks"]+=1
     if q is None:continue
     h,e,c,probes=dfs(q);assert h==h_oracle(q)
     part=tuple(sorted((*parent,(i,val))))
     slicer=tuple(dict(part).get(j,slice(None)) for j in range(nvars));assert h==int(valid[slicer].any())
     if h not in audited:
      assert literal(q)==(h,e,c,probes);audited.add(h);stat["literalDFSAudits"]+=1
     rowid=pid+"-S"+str(ix).zfill(4);ix+=1
     g=graph_record(arity,n,K,masks,L,E,H,part)
     write(gz,{"id":rowid,"family":family,"split":"test",**g,"label":h})
     cost=e+c
     write(cz,{"id":rowid,"presentation":pid,"family":family,"broadGroup":"finite-relational-structures",
               "h":h,"c":cost,"expansions":e,"childGacCalls":c,"childLocalTableProbes":probes,
               "firstWitnessCost":cost if h else None,"failedExhaustCost":cost if not h else None,"survivesLocalFilter":True})
     write(sz,{"id":rowid,"priority":symbolic(q)})
     rows.append({"id":rowid,"candidate":val,"label":h,"h":h,"c":cost,"survivesLocalFilter":True,"assignments":part,"propagatedDomains":q})
     children.append((q,part));stat["graphs"]+=1;stat["positive"]+=h;stat["negative"]+=1-h
    p=sum(r["h"]for r in rows);q=len(rows)-p;stat["completeFrontiers"]+=1;stat["survivorChildren"]+=len(rows)
    stat["mixedGroups"]+=int(bool(p and q));stat["allPositiveGroups"]+=int(bool(p and not q));stat["allNegativeGroups"]+=int(bool(q and not p))
    stat["singletonGroups"]+=int(len(rows)==1);stat["emptyGroups"]+=int(not rows);stat["positiveNegativePairs"]+=p*q
    write(fz,{"id":gid,"presentation":pid,"family":family,"broadGroup":"finite-relational-structures","split":"test",
              "parentAssignments":parent,"nextSymbol":i,"terminalWitness":False,"domainSize":K,
              "allPropagatedCandidates":bits(d[i]),"soundSurvivorDomain":[r["candidate"]for r in rows],"completeSurvivorObserved":True,
              "children":rows,"observedPositiveSurvivors":p,"observedNegativeSurvivors":q,"mixedSurvivors":bool(p and q),"positiveNegativePairs":p*q})
    if depth<MAX_PARENT_DEPTH:
     for sub,part in children:walk(sub,part,depth+1)
   if root is None:
    assert not valid.any();stat["rootFiltered"]+=1
   else:
    assert dfs(root)[0]==int(valid.any());walk(root,(),0)
   stat["positiveRoot"]+=int(valid.any())
   totals.update(stat);families[family].update(stat)
   meta.append({"id":pid,"gadget":gadget,"family":family,"broadGroup":"finite-relational-structures","arity":arity,"domain":n,"colors":K,
                "canonicalSource":source,"canonicalSourceSha256":digest(source),"canonicalTargetSha256":targethash,
                "targetRelations":masks,"sourceLists":L,"sourceBinaryDisjoint":E,"sourceTripleNAE":H,"candidateGrammar":"all atomic marked primitive predicates, all arg permutations dedup by exact symmetric relation",
                "fullSolutions":int(valid.sum()),"stats":dict(stat)})
   print(gadget,"colors",K,"states",stat["graphs"],"mixed",stat["mixedGroups"],"full assignments",stat["fullAssignments"],flush=True)
   gac.cache_clear();dfs.cache_clear()
 report={"version":VERSION,"seed":SEED,"scope":"finite marked relational predicate interpretations on fixed finite models; candidate atomic symmetric relations corresponding to disjoint colors; source extensional lists and graph disjointness/hypergraph NAE. Constructed hard cyclic GAC-gap proxies, not universal theory morphisms.",
         "predeclaredGrammar":{"coreCatalog":[x[0]for x in core_catalog()],"gadgets":["single","wide","dual","threshold"],"maxParentDepth":MAX_PARENT_DEPTH,
           "candidate":"all nonempty pairwise-disjoint marked primitive relations; independently permuted arguments dedup (all symmetric)","selection":"all canonical distinct catalogue presentations, every structurally reached parent through depth 2, all surviving children including singleton/all-hit/all-fail; terminal/empty groups recorded"},
         "preliminaryFail":"Earlier random predicate formula v1 produced 337 complete binary groups but zero mixed after GAC; stopped on hypergraph integer-width bug, superseded and excluded from this fresh benchmark. This v2 is a separately declared structured-hardness catalogue, not model tuning.",
         "canonicalization":"exact source variable permutation within invariant structural profiles, marker/color relabeling by incidence columns, unordered symmetric constraint endpoints and axiom order. Argument permutations and quantified alpha renames canonicalized by full symmetric relations/tuple formulation. Exact target domain permutation and primitive relabeling. Random global relabel invariant verified per catalogue item; cross-old syntactic kind invariant checked.",
         "existingCorpusAudit":existing,"labels":"independent direct finite relation equality/intersection table compared to list/inequality/NAE algebra; exhaustive full assignment tensor vs GAC DFS checked all observed states, roots; uncached DFS representative checks",
         "filter":"generalized arc consistency fixed point across exact relation constraint tables",
         "cost":"least canonical unresolved nonsingleton variable, eager GAC check every propagated-domain candidate, ascending candidate DFS stop first witness/exhaustion; c=expansions+child GAC calls",
         "symbolicPriority":"higher is sum log(number of locally allowed tuples in propagated domains / total tuple choices for each constraint), no labels or global completion counts",
         "counts":dict(totals),"families":{f:dict(v)for f,v in families.items()},"files":{p.name:sha(p)for p in files.values()},
         "limitations":["heldout only, no fitting; both related families share broad group","structured hardness motifs, not representative of all mathematical theory morphisms","finite target with fixed marked predicate correspondence and atomic candidate grammar; not universal theorem interpretation","depth-limited parent coverage although each emitted frontier complete","canonical isomorphism for this relational list/constraint syntax, not general semantic equivalence"],
         "presentations":meta}
 (out/"FRESH_LIST_MANIFEST.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({k:v for k,v in report.items()if k!="presentations"},indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("base",type=Path);a.add_argument("output",type=Path);v=a.parse_args();run(v.base,v.output)
