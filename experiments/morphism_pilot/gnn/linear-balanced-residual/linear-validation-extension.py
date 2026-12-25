"""Physically split prelabel-first nonlinear linear-factor CSP benchmark."""
import argparse,collections,functools,gzip,hashlib,importlib.util,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import occurrence_graph
def load(name,file):
 spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(file));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
base=load("matched_selector","matched-selector-residual.py")
pf=load("residual_pair_factor","residual-pair-factor.py")
CATALOG={
 "train":{"family":"linear-signed-nae3","seed":3812027,"domain":2,"n":15,"arity":3,"constraints":35,"allowed":6,"count":120,"pin":True,"scope":"all F2^4 nonzero-point Steiner triples"},
 "validation":{"family":"linear-balanced-matching4","seed":3812053,"domain":3,"n":13,"arity":4,"constraints":7,"allowed":9,"count":40,"pin":True,"scope":"7 lines of projective plane PG(2,3) covering every point"},
 "test":{"family":"linear-signed-exacttwo4","seed":3812099,"domain":2,"n":13,"arity":4,"constraints":9,"allowed":6,"count":48,"pin":True,"scope":"9 lines of projective plane PG(2,3) covering every point"}
}
CATALOG["train-extra-360"]={**CATALOG["train"],"seed":3812123,"count":360}
CATALOG["train-extra-720"]={**CATALOG["train"],"seed":3812219,"count":720}
CATALOG["validation-extra-48"]={"family":"linear-balanced-matching3","seed":3812147,"domain":3,"n":9,"arity":3,"constraints":8,"allowed":9,"count":48,"pin":True,"scope":"8 affine-plane F3^2 lines, full coverage; nonfunctional balanced ternary tables"}
DEPTH=2
VERSION="physical-nonlinear-validation-extension-v1"
def h(x):return hashlib.sha256(json.dumps(x,separators=(",",":"),ensure_ascii=False).encode()).hexdigest()
def sha(p):
 q=hashlib.sha256()
 with open(p,"rb")as f:
  for b in iter(lambda:f.read(1<<20),b""):q.update(b)
 return q.hexdigest()
def write(z,x):z.write((json.dumps(x,separators=(",",":"))+"\n").encode())
def bits(x):return tuple(i for i in range(x.bit_length())if x>>i&1)
def sts15():
 return tuple(sorted({tuple(sorted((a-1,b-1,(a^b)-1)))for a in range(1,16)for b in range(a+1,16)}))
def pg2_3():
 def normal(x):
  first=next((v for v in x if v),None)
  return None if first is None else tuple((v*first)%3 for v in x)
 P=sorted(set(normal(x)for x in itertools.product(range(3),repeat=3)if any(x)))
 L=tuple(sorted(tuple(i for i,p in enumerate(P)if sum(a*b for a,b in zip(p,l))%3==0)for l in P))
 assert len(P)==len(L)==13 and all(len(l)==4 for l in L)
 return L
def affine9():
 P=list(itertools.product(range(3),repeat=2));L=[]
 for slope in range(3):
  for b in range(3):L.append(tuple(i for i,(x,y) in enumerate(P)if (y-slope*x-b)%3==0))
 for b in range(3):L.append(tuple(i for i,(x,y) in enumerate(P)if x==b))
 assert len(L)==12 and all(len(l)==3 for l in L)
 return tuple(sorted(L))
def scopes(config,rng):
 if config["family"]=="linear-signed-nae3":return sts15()
 L=affine9() if config["family"]=="linear-balanced-matching3" else pg2_3()
 for _ in range(1000):
  s=tuple(sorted(rng.sample(L,config["constraints"])))
  if len(set(itertools.chain.from_iterable(s)))==config["n"]:return s
 raise RuntimeError("scope coverage")
def generate(config,rng):
 d=config["domain"];ar=config["arity"];U=tuple(itertools.product(range(d),repeat=ar));T=[]
 for s in scopes(config,rng):
  if config["family"]=="linear-signed-nae3":
   signs=tuple(rng.randrange(2)for _ in range(ar))
   allowed=tuple(x for x in U if 0<sum(a^b for a,b in zip(x,signs))<ar)
  elif config["family"]=="linear-signed-exacttwo4":
   signs=tuple(rng.randrange(2)for _ in range(ar))
   allowed=tuple(x for x in U if sum(a^b for a,b in zip(x,signs))==2)
  else:
   while True:
    rows=set()
    while len(rows)<config["allowed"]:
     P=[rng.sample(range(d),d)for _ in range(ar)]
     q={tuple(p[i]for p in P)for i in range(d)}
     if not q&rows:rows|=q
    if config["family"]!="linear-balanced-matching3" or any(len({(r[i],r[j]) for r in rows})<len(rows) for i,j in itertools.combinations(range(ar),2)):break
   allowed=tuple(sorted(rows))
  assert len(allowed)==config["allowed"]
  for i in range(ar):
   assert len(set(collections.Counter(x[i]for x in allowed).values()))==1
  T.append((s,allowed))
 if config["pin"]:T.append(((0,),((0,),)))
 return tuple(sorted(T))
def invariant(tables,config):
 main=[(s,r)for s,r in tables if len(s)>1]
 # All non-unary factor scopes overlap in at most one variable, each single-coordinate projection uniform full-domain.
 assert all(len(set(a)&set(b))<=1 for (a,_),(b,_)in itertools.combinations(main,2))
 for sc,R in main:
  assert len(R)==config["allowed"]and len(sc)==config["arity"]
  for i in range(len(sc)):
   m=collections.Counter(x[i]for x in R);assert len(m)==config["domain"]and len(set(m.values()))==1
def prelabel(split,out):
 out.mkdir(parents=True,exist_ok=True);p=out/"LINEAR_PRELABEL.json"
 if p.exists():raise RuntimeError("prelabel manifest exists; refuse overwrite")
 C=CATALOG[split];fold="train" if split.startswith("train") else "validation" if split.startswith("validation") else split
 external=set()
 for p0 in out.parent.glob("*/PRELABEL_HASHES.json"):
  if p0.parent!=out:external.update(json.loads(p0.read_text())["fingerprints"])
 rng=random.Random(C["seed"]);seen=set();present=[];attempts=0;external_rejected=0;ds=(C["domain"],)*C["n"]
 while len(present)<C["count"]:
  attempts+=1
  if attempts>100*C["count"]:raise RuntimeError("prelabel invariant saturation; no labels computed")
  T=generate(C,rng);invariant(T,C);sig=base.fingerprint(ds,T)
  if sig in external:external_rejected+=1;continue
  if sig in seen:continue
  # Alias replay on every instance before exact label generation.
  aa,tt=base.alias(ds,T,rng);assert base.fingerprint(aa,tt)==sig
  seen.add(sig);i=len(present)
  present.append({"id":"LIN-"+split+"-"+str(i).zfill(3),"family":C["family"],"broadGroup":C["family"],"split":fold,
                  "domainSizes":ds,"tables":[{"scope":s,"allowedRows":R}for s,R in T],"prelabelFingerprint":sig})
 M={"version":VERSION,"config":C,"split":fold,"cohort":split,"externalAliasesRejected":external_rejected,"instancesSelectedBeforeLabels":len(present),"attempts":attempts,
    "scopeInvariant":"linear non-unary factor scopes (intersection <=1), full uniform unary marginals; pair-factor support product at unrestricted domains before pin/assignments",
    "aliasInvariant":"8-round colored incidence WL, conservative reject equal fingerprints, independent variable/value/argument/constraint relabel replay on every retained prelabel instance",
    "selection":"fixed seed and count of unique presentations, independent of all satisfiability labels, costs or rank outcomes; validation pin added after unpinned structural WL saturation before labels",
    "presentations":present}
 p.write_text(json.dumps(M,indent=2)+"\n")
 (out/"PRELABEL_HASHES.json").write_text(json.dumps({"split":fold,"cohort":split,"family":C["family"],"signature":[C["domain"],C["arity"],C["allowed"]],"prelabelSha256":sha(p),"fingerprints":sorted(seen)},indent=2)+"\n")
 print("prelabel",split,len(present),"attempts",attempts,"sha",sha(p),flush=True)
def labels(split,out):
 from contextlib import ExitStack
 C=CATALOG[split];fold="train" if split.startswith("train") else "validation" if split.startswith("validation") else split;pre=out/"LINEAR_PRELABEL.json";M=json.loads(pre.read_text());assert M["split"]==fold and M["config"]==C
 frozen=json.loads((out/"PRELABEL_HASHES.json").read_text());assert frozen["prelabelSha256"]==sha(pre)
 globalAudit=json.loads((out.parent/"VALIDATION_EXTENSION_PRELABEL_AUDIT.json").read_text());assert globalAudit["prelabelSha256"]==sha(pre) and globalAudit["graphEncodingSha256"]==sha(Path(occurrence_graph.__file__))
 if (out/"LINEAR_LABEL_MANIFEST.json").exists():raise RuntimeError("refuse overwrite labeled corpus")
 files={k:out/("linear-"+k+".jsonl.gz")for k in ("graphs","frontiers","costs","symbolic","pair-symbolic","train-regret")}
 def gz(stack,p):
  return stack.enter_context(gzip.GzipFile(filename="",fileobj=stack.enter_context(open(p,"wb")),mode="wb",mtime=0))
 stat=collections.Counter();reportrows=[];pairtimes=[];scalarpairs=[]
 with ExitStack()as stack:
  G,F,CZ,S,PS,R=[gz(stack,files[k])for k in ("graphs","frontiers","costs","symbolic","pair-symbolic","train-regret")]
  for p0 in M["presentations"]:
   pid=p0["id"];ds=tuple(p0["domainSizes"]);T=tuple((tuple(q["scope"]),tuple(map(tuple,q["allowedRows"])))for q in p0["tables"])
   assert base.fingerprint(ds,T)==p0["prelabelFingerprint"];invariant(T,C)
   valid=base.exact_tensor(ds,T)
   # Independent direct fully assigned relation membership enumeration; all retained instances labeled, no selection.
   proof=base.independent_valid(ds,T);assert len(proof)==int(valid.sum())
   assert {tuple(row)for row in np.argwhere(valid)}==set(proof)
   init,gac,dfs,support=base.solver(ds,base.compile_tables(T));root,_=gac(init)
   st=collections.Counter(presentations=1,fullAssignments=math.prod(ds));idx=0
   def emit_terminal(parent,D=None,filtered=False):
    gid="LIN-FRONTIER-"+h([pid,parent,None])
    write(F,{"id":gid,"presentation":pid,"family":C["family"],"broadGroup":C["family"],"split":fold,"splits":{"linear-v1":fold},"parentAssignments":parent,"parentDomains":D,"nextSymbol":None,"terminalWitness":not filtered,"rootFiltered":filtered,"domainSize":0,"soundSurvivorDomain":[],"completeSurvivorObserved":True,"children":[],"observedPositiveSurvivors":0,"observedNegativeSurvivors":0,"positiveNegativePairs":0})
   def walk(dom,assigned,depth):
    nonlocal idx
    st["parents"]+=1;i=next((i for i,x in enumerate(dom)if x.bit_count()>1),None)
    if i is None:st["terminalParents"]+=1;emit_terminal(assigned,dom);return
    gid="LIN-FRONTIER-"+h([pid,assigned,i]);rows=[];children=[]
    for val in bits(dom[i]):
     sub,pr=gac(dom[:i]+(1<<val,)+dom[i+1:]);st["candidateGacChecks"]+=1
     if sub is None:continue
     hit,e,c,probes=dfs(sub);part=tuple(sorted((*assigned,(i,val))))
     oracle=int(any(all(m[j]==v for j,v in part)for m in proof));assert hit==oracle==int(valid[np.ix_(*(bits(x)for x in sub))].any())
     fractions=support(sub);priority=sum(math.log(q)for q in fractions)
     start=time.perf_counter_ns();pairscore,scalar,corr,pairs,zero,checked=pf.score(T,tuple(bits(x)for x in sub),idx==0);pairtimes.append(time.perf_counter_ns()-start)
     assert abs(scalar-priority)<1e-10
     rid=pid+"-S"+str(idx).zfill(4);idx+=1;work=e+c
     write(G,{"id":rid,"family":C["family"],"split":fold,**occurrence_graph.graph(ds,T,part,sub,fractions),"label":hit})
     write(CZ,{"id":rid,"presentation":pid,"family":C["family"],"broadGroup":C["family"],"split":fold,"splits":{"linear-v1":fold},"h":hit,"c":work,"expansions":e,"childGacCalls":c,"childLocalTableProbes":probes,"firstWitnessCost":work if hit else None,"failedExhaustCost":work if not hit else None,"survivesLocalFilter":True})
     write(S,{"id":rid,"priority":priority});write(PS,{"id":rid,"priority":pairscore})
     rows.append({"id":rid,"candidate":val,"h":hit,"c":work,"label":hit,"survivesLocalFilter":True,"assignments":part,"propagatedDomains":sub,"scalar":priority,"pairScore":pairscore})
     children.append((sub,part));st["graphs"]+=1;st["positive"]+=hit;st["negative"]+=1-hit;st["pairJoins"]+=pairs;st["zeroJoint"]+=zero;st["pairDirectChecks"]+=checked
    pos=sum(x["h"]for x in rows);neg=len(rows)-pos;st["groups"]+=1;st["mixed"]+=bool(pos and neg);st["allPositive"]+=bool(pos and not neg);st["allNegative"]+=bool(neg and not pos);st["empty"]+=not rows;st["singleton"]+=len(rows)==1
    st["positiveNegativePairs"]+=pos*neg
    for a,b in itertools.combinations(rows,2):
     if a["h"]!=b["h"]:
      p0,n0=(a,b)if a["h"]else(b,a)
      st["scalarPNWins"]+=p0["scalar"]>n0["scalar"]+1e-12;st["scalarPNTies"]+=abs(p0["scalar"]-n0["scalar"])<=1e-12
      st["pairPNWins"]+=p0["pairScore"]>n0["pairScore"]+1e-12;st["pairPNTies"]+=abs(p0["pairScore"]-n0["pairScore"])<=1e-12
     delta=b["h"]*a["c"]-a["h"]*b["c"]
     if delta and fold=="train":
      write(R,{"frontierId":gid,"presentation":pid,"family":C["family"],"broadGroup":C["family"],"leftId":a["id"],"rightId":b["id"],"leftCandidate":a["candidate"],"rightCandidate":b["candidate"],"leftH":a["h"],"rightH":b["h"],"leftC":a["c"],"rightC":b["c"],"delta":delta,"preferred":"right"if delta>0 else"left","weight":abs(delta),"completeSurvivorObserved":True});st["trainRegretPairs"]+=1
    for method,key in (("grammar",None),("scalar","scalar"),("pair","pairScore")):
     ordered=sorted(rows,key=lambda x:(-round(x[key],12),x["candidate"]))if key else rows
     for x in ordered:
      st[method+"Work"]+=x["c"]
      if x["h"]:break
    for x in rows:x.pop("scalar");x.pop("pairScore")
    write(F,{"id":gid,"presentation":pid,"family":C["family"],"broadGroup":C["family"],"split":fold,"splits":{"linear-v1":fold},"parentAssignments":assigned,"parentDomains":dom,"nextSymbol":i,"domainSize":ds[i],"allPropagatedCandidates":bits(dom[i]),"soundSurvivorDomain":[x["candidate"]for x in rows],"completeSurvivorObserved":True,"children":rows,"observedPositiveSurvivors":pos,"observedNegativeSurvivors":neg,"positiveNegativePairs":pos*neg})
    if depth<DEPTH:
     for sub,part in children:walk(sub,part,depth+1)
   if root is None:
    assert not proof;st["rootFiltered"]+=1;st["parents"]+=1;emit_terminal((),None,True)
   else:
    assert dfs(root)[0]==int(bool(proof));st["rootPositive"]+=bool(proof);walk(root,(),0)
   stat.update(st);reportrows.append({**p0,"fullSolutions":len(proof),"stats":dict(st)})
   gac.cache_clear();dfs.cache_clear();support.cache_clear()
   if len(reportrows)%10==0:print(split,len(reportrows),dict(stat),flush=True)
 report={"version":VERSION,"graphEncoding":"occurrence-local-v2","graphEncodingSha256":sha(Path(occurrence_graph.__file__)),"split":fold,"cohort":split,"config":C,"prelabelSha256":sha(pre),"depth":DEPTH,
         "scope":"Actual nonlinear finite CSP assignment states, ungated linear factor scopes with balanced unary marginals; all unique instances selected before labels. No existing holdout read or modified.",
         "labels":"full tensor vs independent exact fully assigned membership enumeration; every observed h cross-checked against complete assignment list and GAC DFS. Exact fixed canonical eager GAC work.",
         "priority":"common GAC; scalar log local support; predeclared pair-overlap correction exact joins, floor zero joint and no pruning. Both ranking methods equal survivor set and tie at rounded 12 decimals. Stronger joint symbolic is heuristic, not true joint probability.",
         "counts":dict(stat),"pairScoreTotalMs":sum(pairtimes)/1e6,"files":{p.name:sha(p)for p in files.values()},"presentations":reportrows}
 assert sha(pre)==frozen["prelabelSha256"]
 (out/"LINEAR_LABEL_MANIFEST.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({k:v for k,v in report.items()if k!="presentations"},indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("split",choices=["validation-extra-48"]);a.add_argument("stage",choices=["prelabel","label"]);a.add_argument("out",type=Path);q=a.parse_args();(prelabel if q.stage=="prelabel"else labels)(q.split,q.out)
