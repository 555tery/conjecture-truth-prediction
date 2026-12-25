
import argparse,collections,functools,gzip,hashlib,importlib.util,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import occurrence_graph
def load(name,file):
 spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(file));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
base=load("matched_selector","matched-selector-residual.py")
pf=load("residual_pair_factor","residual-pair-factor.py")
old=load("physical_linear_balanced","physical-linear-balanced-csp.py")
VERSION="physical-diverse-finite-csp-v1"
DEPTH=2
def spec(family,seed,domain,n,arity,constraints,pins,count,scope):
 return dict(family=family,seed=seed,domain=domain,n=n,arity=arity,constraints=constraints,pins=pins,count=count,scope=scope)
CATALOG={
 "train-edge-a":spec("cubic-edge-coloring",4712011,3,12,3,8,2,40,"connected simple cubic graph on 8 vertices; edge variables; all-different per vertex"),
 "train-edge-b":spec("cubic-edge-coloring",4712017,3,12,3,8,3,40,"connected simple cubic graph on 8 vertices; edge variables; all-different per vertex"),
 "train-perm-a":spec("heterogeneous-permutation-union",4712023,4,10,2,15,2,40,"connected simple random graph; independent union two disjoint bijection tables per edge"),
 "train-perm-b":spec("heterogeneous-permutation-union",4712033,4,10,2,15,2,40,"connected simple random graph; independent union two disjoint bijection tables per edge"),
 "train-order-a":spec("twisted-betweenness",4712039,3,12,3,16,2,40,"connected 16 distinct triple scopes; 12 inclusive between, 4 complementary outside; coordinate aliases"),
 "train-order-b":spec("twisted-betweenness",4712051,3,12,3,16,2,40,"connected 16 distinct triple scopes; 12 inclusive between, 4 complementary outside; coordinate aliases"),
 "validation-a":spec("twisted-quadrilateral-disequality",4712063,3,12,4,20,3,32,"connected 20 distinct quadruple scopes; independently twisted modular sum disequality"),
 "validation-b":spec("twisted-quadrilateral-disequality",4712071,3,12,4,20,3,32,"connected 20 distinct quadruple scopes; independently twisted modular sum disequality"),
 "test-a":spec("twisted-two-color-pattern4",4712081,3,12,4,16,3,32,"connected 16 distinct quadruple scopes; exactly two distinct colors, independent coordinate aliases"),
 "test-b":spec("twisted-two-color-pattern4",4712093,3,12,4,16,3,32,"connected 16 distinct quadruple scopes; exactly two distinct colors, independent coordinate aliases")
}
sha=old.sha
def fold(cohort):return cohort.split("-")[0]
def connected(n,scopes):
 reach={0};changed=True
 while changed:
  prev=len(reach)
  for s in scopes:
   if reach.intersection(s):reach.update(s)
  changed=len(reach)!=prev
 return len(reach)==n
def random_scopes(n,ar,m,r):
 U=list(itertools.combinations(range(n),ar))
 for _ in range(1000):
  s=tuple(sorted(r.sample(U,m)))
  if connected(n,s):return s
 raise RuntimeError("scope connectedness")
def cubic(n,r):
 for _ in range(10000):
  stubs=[v for v in range(n)for _ in range(3)];r.shuffle(stubs)
  E=tuple(sorted(tuple(sorted(stubs[i:i+2]))for i in range(0,len(stubs),2)))
  if len(set(E))!=len(E) or any(a==b for a,b in E) or not connected(n,E):continue
  return tuple(tuple(i for i,e in enumerate(E)if v in e)for v in range(n))
 raise RuntimeError("cubic sampling")
def generate(C,r):
 d=C["domain"];n=C["n"];ar=C["arity"];m=C["constraints"];fam=C["family"];U=tuple(itertools.product(range(d),repeat=ar));T=[]
 if fam=="cubic-edge-coloring":
  S=cubic(m,r);allowed=tuple(x for x in U if len(set(x))==ar)
  T.extend((tuple(sorted(s)),allowed)for s in S)
 else:
  S=random_scopes(n,ar,m,r)
  order=list(range(m));r.shuffle(order);out=set(order[:4])
  for j,s in enumerate(S):
   if fam=="heterogeneous-permutation-union":
    a=r.sample(range(d),d)
    while True:
     b=r.sample(range(d),d)
     if all(x!=y for x,y in zip(a,b)):break
    R=tuple(sorted((i,x)for i in range(d)for x in (a[i],b[i])))
   else:
    # Independent coordinate permutations hide raw labels; no outcome inference.
    p=[r.sample(range(d),d)for _ in range(ar)];v=[r.randrange(d)for _ in range(ar)];k=r.randrange(1,d)
    order0=list(range(ar));r.shuffle(order0)
    def accept(x):
     y=tuple(p[i][x[i]]for i in order0)
     if fam=="twisted-betweenness":
      inside=min(y[0],y[2])<=y[1]<=max(y[0],y[2])
      return inside != (j in out)
     if fam=="twisted-quadrilateral-disequality":
      return (y[0]+y[1]-y[2]-y[3])%d!=k
     if fam=="twisted-two-color-pattern4":
      return len(set(y))==2
     raise ValueError(fam)
    R=tuple(x for x in U if accept(x))
   T.append((s,R))
 for i in sorted(r.sample(range(n),C["pins"])):T.append(((i,),((r.randrange(d),),)))
 return tuple(sorted(T))
def invariant(T,C):
 n=C["n"];ar=C["arity"];d=C["domain"];fam=C["family"]
 main=[(s,R)for s,R in T if len(s)>1];pin=[(s,R)for s,R in T if len(s)==1]
 assert len(main)==C["constraints"] and len(pin)==C["pins"]
 assert connected(n,[s for s,R in main])
 assert len(set(s for s,R in main))==len(main)
 assert len(set(s for s,R in pin))==len(pin)
 for s,R in main:
  assert len(s)==ar and len(set(s))==ar and len(set(R))==len(R) and all(len(x)==ar and all(0<=v<d for v in x)for x in R)
  if fam=="cubic-edge-coloring":assert len(R)==math.factorial(ar) and all(len(set(x))==ar for x in R)
  if fam=="heterogeneous-permutation-union":
   assert len(R)==2*d and all(len([x for x in R if x[i]==v])==2 for i in range(2)for v in range(d))
  if fam=="twisted-betweenness":assert len(R)in (17,10)
  if fam=="twisted-quadrilateral-disequality":assert len(R)==d**4-d**3
  if fam=="twisted-two-color-pattern4":assert len(R)==math.comb(d,2)*(2**4-2)
 if fam=="cubic-edge-coloring":
  c=collections.Counter(i for s,R in main for i in s);assert len(c)==n and set(c.values())=={2}
 if fam=="twisted-betweenness":assert collections.Counter(len(R)for s,R in main)=={17:12,10:4}
def prelabel(cohort,out,old_ledgers):
 out.mkdir(parents=True,exist_ok=True);p=out/"LINEAR_PRELABEL.json"
 if p.exists():raise RuntimeError("prelabel exists")
 C=CATALOG[cohort];f=fold(cohort);ds=(C["domain"],)*C["n"];r=random.Random(C["seed"]);seen=set();external=set();rows=[];attempts=0
 # Previous dataset labels and manifest contents never accessed; hash-only duplicate rejection.
 for q in old_ledgers:
  external.update(json.loads(q.read_text())["fingerprints"])
 for q in out.parent.glob("*/PRELABEL_HASHES.json"):
  if q.parent!=out:external.update(json.loads(q.read_text())["fingerprints"])
 collisions=0
 while len(rows)<C["count"]:
  attempts+=1
  if attempts>1000*C["count"]:raise RuntimeError("prelabel fingerprint saturation; no labels computed")
  T=generate(C,r);invariant(T,C);sig=base.fingerprint(ds,T)
  if sig in seen or sig in external:collisions+=1;continue
  aa,tt=base.alias(ds,T,r);assert base.fingerprint(aa,tt)==sig
  seen.add(sig)
  rows.append({"id":"DIVERSE-"+cohort+"-"+str(len(rows)).zfill(3),"family":C["family"],"broadGroup":C["family"],"split":f,"domainSizes":ds,
               "tables":[{"scope":s,"allowedRows":R}for s,R in T],"prelabelFingerprint":sig})
 M={"version":VERSION,"cohort":cohort,"split":f,"config":C,"instancesSelectedBeforeLabels":len(rows),"attempts":attempts,"fingerprintCollisionsRejected":collisions,
    "selection":"Fixed independent seed, counts, topology and relation grammar; no outcome/cost based sampling. Duplicate rejection uses only canonicalizing fingerprint, never labels.",
    "scopeInvariant":"Connected finite constraint incidence, distinct nonunary scopes, fixed unary clue count; family-specific relation semantics.",
    "aliasInvariant":"8-round colored incidence WL; equal signatures conservatively rejected; exact graph alias replay during global audit.","presentations":rows}
 p.write_text(json.dumps(M,indent=2)+"\n")
 (out/"PRELABEL_HASHES.json").write_text(json.dumps({"split":f,"cohort":cohort,"family":C["family"],"prelabelSha256":sha(p),"fingerprints":sorted(seen)},indent=2)+"\n")
 print(cohort,"prelabel",len(rows),"attempts",attempts,"sha",sha(p),flush=True)
def labels(cohort,out):
 # Same frozen, independently audited evaluator implementation as prior linear pilot; no changes to solver or cost semantics.
 # Adapt only cohort naming, topology invariants, and report wording.
 s=Path(old.__file__).read_text()
 src=s[s.index("def labels("):s.index('if __name__=="__main__":')]
 src=src.replace('fold="train" if split.startswith("train") else split','fold=split.split("-")[0]')
 src=src.replace('LIN-FRONTIER-','DIVERSE-FRONTIER-')
 src=src.replace('linear-v1','diverse-v1')
 src=src.replace('Actual nonlinear finite CSP assignment states, ungated linear factor scopes with balanced unary marginals; all unique instances selected before labels. No existing holdout read or modified.','Actual heterogeneous finite CSP assignment states, family-specific connected scopes and fixed clues; all unique instances selected before labels. No prior holdout labels read or modified.')
 # Reuse numerical and graph functions without touching prior corpus.
 env=dict(globals());env.update(h=old.h,write=old.write,bits=old.bits)
 exec(src,env);env["labels"](cohort,out)
def audit(root,old_ledgers):
 seen=set();ids=set();cohorts={};family_splits={};old_seen=set();r=random.Random(4712147)
 for q in old_ledgers:old_seen.update(json.loads(q.read_text())["fingerprints"])
 for cohort,C in CATALOG.items():
  p=root/cohort/"LINEAR_PRELABEL.json";q=root/cohort/"PRELABEL_HASHES.json";M=json.loads(p.read_text());F=json.loads(q.read_text())
  assert M["config"]==C and M["split"]==F["split"]==fold(cohort)
  assert len(M["presentations"])==len(F["fingerprints"])==C["count"] and F["prelabelSha256"]==sha(p)
  assert not (set(F["fingerprints"])&(seen|old_seen));seen.update(F["fingerprints"])
  family_splits.setdefault(C["family"],set()).add(fold(cohort))
  for v in M["presentations"]:
   assert set(v)=={"id","family","broadGroup","split","domainSizes","tables","prelabelFingerprint"} and v["split"]==fold(cohort)
   assert v["id"]not in ids;ids.add(v["id"])
   ds=tuple(v["domainSizes"]);T=tuple((tuple(t["scope"]),tuple(map(tuple,t["allowedRows"])))for t in v["tables"]);invariant(T,C)
   assert base.fingerprint(ds,T)==v["prelabelFingerprint"] and v["prelabelFingerprint"]in F["fingerprints"]
   fractions=[len(R)/math.prod(ds[i]for i in scope)for scope,R in T]
   assert occurrence_graph.alias_check(ds,T,[],[(1<<d)-1 for d in ds],fractions,r)
  cohorts[cohort]={"split":fold(cohort),"family":C["family"],"count":C["count"],"prelabelSha256":sha(p),"hashManifestSha256":sha(q),"graphAliasChecks":C["count"],"attempts":M["attempts"]}
  print(cohort,C["count"],"hash/alias PASS",flush=True)
 assert all(len(s)==1 for s in family_splits.values())
 report={"version":VERSION,"cohorts":cohorts,"total":len(ids),"uniqueFingerprints":len(seen),"familySplitDisjoint":True,
   "oldHashLedgersCompared":[{"path":str(q),"sha256":sha(q)}for q in old_ledgers],"oldLabelsRead":False,"oldFingerprintOverlap":0,
   "graphEncoding":"occurrence-local-v2","graphEncodingSha256":sha(Path(occurrence_graph.__file__)),
   "generatorSha256":sha(Path(__file__)),"evaluatorSourceSha256":sha(Path(old.__file__)),
   "scope":"Before labels, physically separate manifests, exact attributed graph alias replay, WL invariant duplicate rejection, all family splits disjoint. No old labels/costs read."}
 (root/"PRELABEL_GLOBAL_AUDIT.json").write_text(json.dumps(report,indent=2)+"\n")
 print("GLOBAL",len(ids),sha(root/"PRELABEL_GLOBAL_AUDIT.json"))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("stage",choices=["prelabel","audit","label"]);a.add_argument("root",type=Path);a.add_argument("--cohort",choices=CATALOG);a.add_argument("--old-ledger",type=Path,action="append",default=[]);q=a.parse_args()
 if q.stage=="prelabel":
  for c in ([q.cohort]if q.cohort else CATALOG):prelabel(c,q.root/c,q.old_ledger)
 elif q.stage=="audit":audit(q.root,q.old_ledger)
 else:
  assert q.cohort;labels(q.cohort,q.root/q.cohort)

