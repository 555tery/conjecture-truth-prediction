
import argparse,collections,importlib.util,itertools,math,random,json
from pathlib import Path
def load(name,file):
 spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(file));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
div=load("diverse","physical-diverse-finite-csp.py")
VERSION="physical-parity-cycle-train-extension-v1"
DEPTH=4
CATALOG={
 "train-tseitin-a":dict(family="tseitin-charge-disjunction",seed=4923011,domain=2,n=16,arity=4,constraints=8,vertices=8,count=60,scope="8-vertex connected cubic graph,12 edge bits,4 parameter bits, parity charges; 4 auxiliary distinct nonaffine clauses"),
 "train-tseitin-b":dict(family="tseitin-charge-disjunction",seed=4923017,domain=2,n=19,arity=4,constraints=10,vertices=10,count=60,scope="10-vertex connected cubic graph,15 edge bits,4 parameter bits, parity charges; 4 auxiliary distinct nonaffine clauses"),
 "train-cycle-a":dict(family="cycle-space-parity-disjunction",seed=4923023,domain=2,n=14,arity=3,constraints=13,vertices=10,count=60,scope="10-vertex connected graph,13 edges,3-cycle all parameter z0,random remaining edge parameters/charges; 4 auxiliary distinct nonaffine clauses"),
 "train-cycle-b":dict(family="cycle-space-parity-disjunction",seed=4923037,domain=2,n=16,arity=3,constraints=15,vertices=12,count=60,scope="12-vertex connected graph,15 edges,3-cycle all parameter z0,random remaining edge parameters/charges; 4 auxiliary distinct nonaffine clauses")
}
def parity(scope,b):
 return (tuple(sorted(scope)),tuple(x for x in itertools.product(range(2),repeat=len(scope))if sum(x)%2==b))
def clauses(r):
 U=tuple(itertools.product(range(2),repeat=3))
 while True:
  bad=set(r.sample(U,4));good=set(U)-bad
  if any(tuple(a^b^c for a,b,c in zip(x,y,z))not in good for x,y,z in itertools.product(good,repeat=3)):break
 return [((1,2,3),tuple(x for x in U if x!=b))for b in sorted(bad)]
def network(v,e,r):
 E={(0,1),(0,2),(1,2)}
 for i in range(3,v):E.add((r.randrange(i),i))
 while len(E)<e:
  a,b=sorted(r.sample(range(v),2));E.add((a,b))
 return tuple(sorted(E))
def generate(C,r):
 v=C["vertices"];T=[]
 if C["family"]=="tseitin-charge-disjunction":
  S=div.cubic(v,r)
  assignments=[0,1,1,2,2,3,3]+[None]*(v-7);r.shuffle(assignments)
  for s,z in zip(S,assignments):
   scope=[4+i for i in s]+([]if z is None else[z]);T.append(parity(scope,r.randrange(2)))
 else:
  E=network(v,C["constraints"],r);tri={(0,1),(0,2),(1,2)}
  for a,b in E:T.append(parity((0 if (a,b)in tri else r.randrange(4),4+a,4+b),r.randrange(2)))
 T+=clauses(r)
 return tuple(sorted(T))
def invariant(T,C):
 n=C["n"];v=C["vertices"];assert len(T)==C["constraints"]+4
 P=[];cla=[];U=set(itertools.product(range(2),repeat=3))
 for s,R in T:
  assert len(s)==len(set(s)) and all(0<=i<n for i in s) and len(R)==len(set(R))
  if s==(1,2,3)and len(R)==7:cla.append(next(iter(U-set(R))))
  else:
   assert len(R)==2**(len(s)-1) and len({sum(x)%2 for x in R})==1
   assert R==parity(s,sum(R[0])%2)[1];P.append((s,R))
 assert len(set(cla))==4 and len(P)==C["constraints"]
 good=U-set(cla);assert any(tuple(a^b^c for a,b,c in zip(x,y,z))not in good for x,y,z in itertools.product(good,repeat=3))
 if C["family"]=="tseitin-charge-disjunction":
  ds=collections.Counter(i for s,R in P for i in s);assert ds[0]==1 and all(ds[i]==2 for i in range(1,n))
  assert all(len([i for i in s if i>=4])==3 and len([i for i in s if i<4])<=1 for s,R in P)
  E=[]
  for i in range(4,n):
   ends=[j for j,(s,R)in enumerate(P)if i in s];assert len(ends)==2;E.append(tuple(ends))
  assert len(set(tuple(sorted(e))for e in E))==len(E) and div.connected(v,E)
 else:
  E=[tuple(i-4 for i in s if i>=4)for s,R in P];assert all(len(e)==2 for e in E) and len(set(E))==len(E) and div.connected(v,E)
  assert all(any(s==(0,4+a,4+b) for s,R in P)for a,b in [(0,1),(0,2),(1,2)])
# Reuse prospectively fixed prelabel-only alias/dedup and exact complete-frontier generator; distinct family config and depth.
div.CATALOG=CATALOG;div.VERSION=VERSION;div.DEPTH=DEPTH;div.generate=generate;div.invariant=invariant;div.__file__=__file__
def correct_prelabel_metadata(cohort,out):
 p=out/"LINEAR_PRELABEL.json";q=out/"PRELABEL_HASHES.json";M=json.loads(p.read_text());F=json.loads(q.read_text())
 M["scopeInvariant"]="Unpinned connected parity skeleton, distinct parity scopes; four auxiliary clauses share one scope but have distinct extensional tables; no repeated exact factor."
 M["selection"]="Fixed independent seed, sizes and parity/disjunction grammar; no outcome/cost based sampling. Tseitin root ambiguity follows structurally from charge sum and connected incidence; no outcome-conditioned rejection. Duplicate rejection uses only canonicalizing fingerprint."
 p.write_text(json.dumps(M,indent=2)+"\n");F["prelabelSha256"]=div.sha(p);q.write_text(json.dumps(F,indent=2)+"\n")
 print(cohort,"correct metadata sha",div.sha(p),flush=True)
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("stage",choices=["prelabel","audit","label"]);a.add_argument("root",type=Path);a.add_argument("--cohort",choices=CATALOG);a.add_argument("--old-ledger",type=Path,action="append",default=[]);q=a.parse_args()
 if q.stage=="prelabel":
  for c in ([q.cohort]if q.cohort else CATALOG):
   div.prelabel(c,q.root/c,q.old_ledger);correct_prelabel_metadata(c,q.root/c)
 elif q.stage=="audit":div.audit(q.root,q.old_ledger)
 else:
  assert q.cohort;div.labels(q.cohort,q.root/q.cohort)

