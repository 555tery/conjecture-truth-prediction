
import argparse,collections,functools,gzip,hashlib,itertools,json,math,statistics,time
from pathlib import Path
def sha(p):
 q=hashlib.sha256()
 with open(p,"rb")as f:
  for b in iter(lambda:f.read(1<<20),b""):q.update(b)
 return q.hexdigest()
def bits(m):return tuple(j for j in range(m.bit_length())if m>>j&1)
def parity_rows(T):
 out=[]
 for s,R in T:
  if len(R)!=2**(len(s)-1):continue
  rhs={sum(x)%2 for x in R}
  if len(rhs)!=1:continue
  b=next(iter(rhs));assert set(R)=={x for x in itertools.product(range(2),repeat=len(s))if sum(x)%2==b}
  out.append((sum(1<<i for i in s),b))
 return out

def gac(D,T,C):
 C["gacCalls"]+=1;d=list(D)
 while True:
  prev=tuple(d)
  for s,R in T:
   C["tableProbes"]+=1
   ok=[x for x in R if all(d[i]>>v&1 for i,v in zip(s,x))]
   if not ok:return None
   for j,i in enumerate(s):
    v=0
    for row in ok:v|=1<<row[j]
    d[i]&=v
    if not d[i]:return None
  if tuple(d)==prev:return tuple(d)

def gaussian(D,eq,C):
 # Extracted algebraic constraints only; clause rows ignored, not misclassified.
 # Substitute exact singleton bits, row-reduce over GF(2), detect inconsistency, expose every implied singleton.
 C["gaussianCalls"]+=1
 fixed=sum(1<<i for i,m in enumerate(D)if m!=3)
 ones=sum(1<<i for i,m in enumerate(D)if m==2)
 basis={}
 for mask,b in eq:
  C["parityRows"]+=1;b^=(mask&ones).bit_count()%2;mask&=~fixed
  while mask:
   p=mask.bit_length()-1
   if p not in basis:basis[p]=(mask,b);break
   a,c=basis[p];mask^=a;b^=c;C["rowXors"]+=1
  if not mask and b:return None
 for p in sorted(basis):
  a,b=basis[p]
  for q in sorted(basis):
   if q<=p:continue
   c,d=basis[q]
   if c>>p&1:basis[q]=(c^a,d^b);C["rowXors"]+=1
 out=list(D)
 for p,(m,b)in basis.items():
  if m.bit_count()==1:out[p]&=1<<b
  if not out[p]:return None
 return tuple(out)
def close(D,T,eq,C,strong):
 while True:
  x=gac(D,T,C)
  if x is None:return None
  if not strong:return x
  y=gaussian(x,eq,C)
  if y is None:return None
  if y==x:return x
  C["gaussianFixedBits"]+=sum(a!=b for a,b in zip(x,y));D=y

def search(D,T,eq,C,strong):
 if D is None:return 0
 C["expansions"]+=1;i=next((i for i,m in enumerate(D)if m.bit_count()>1),None)
 if i is None:return 1
 children=[]
 for v in bits(D[i]):
  C["branchChecks"]+=1;q=close(D[:i]+(1<<v,)+D[i+1:],T,eq,C,strong)
  if q is not None:children.append(q)
 for q in children:
  if search(q,T,eq,C,strong):return 1
 return 0
def read(p):
 with gzip.open(p,"rt")as f:
  for line in f:yield json.loads(line)

def run(root,cohorts):
 report={};overall=collections.Counter()
 for c in cohorts:
  P=root/c;M=json.loads((P/"LINEAR_LABEL_MANIFEST.json").read_text());assert M["split"]=="train"
  T={p["id"]:tuple((tuple(t["scope"]),tuple(map(tuple,t["allowedRows"])))for t in p["tables"])for p in M["presentations"]}
  eq={k:parity_rows(t)for k,t in T.items()};ds={p["id"]:tuple(p["domainSizes"])for p in M["presentations"]}
  count=collections.Counter();cost={"gac":collections.Counter(),"gac-gaussian":collections.Counter()};timing={k:[]for k in cost}
  out=P/"parity-strong-filter.jsonl.gz"
  with open(out,"wb")as f,gzip.GzipFile(filename="",fileobj=f,mode="wb",mtime=0)as z:
   for g in read(P/"linear-frontiers.jsonl.gz"):
    pid=g["presentation"];kept=[];C=collections.Counter()
    for x in g["children"]:
     sub=close(tuple(x["propagatedDomains"]),T[pid],eq[pid],C,True);alive=sub is not None
     assert alive or x["h"]==0
     count["observedStates"]+=1;count["gaussianRejected"]+=not alive;count["gaussianRejectedNegative"]+=not alive and not x["h"];count["keptPositive"]+=alive and x["h"];count["keptNegative"]+=alive and not x["h"]
     if alive:kept.append(x)
     z.write((json.dumps({"id":x["id"],"strongParitySurvives":alive,"strongPropagatedDomains":sub},separators=(",",":"))+"\n").encode())
    before=g["children"];count["gacMixed"]+=bool(any(x["h"]for x in before)and any(not x["h"]for x in before))
    count["gaussianMixed"]+=bool(any(x["h"]for x in kept)and any(not x["h"]for x in kept))
    count["gacPN"]+=sum(x["h"]for x in before)*sum(not x["h"]for x in before);count["gaussianPN"]+=sum(x["h"]for x in kept)*sum(not x["h"]for x in kept)
    count["filterGaussianCalls"]+=C["gaussianCalls"];count["filterRowXors"]+=C["rowXors"];count["filterGacCalls"]+=C["gacCalls"];count["filterTableProbes"]+=C["tableProbes"]
  for p0 in M["presentations"]:
   pid=p0["id"];assert all(d==2 for d in ds[pid]);q=(3,)*len(ds[pid])
   for mode in cost:
    C=collections.Counter();start=time.perf_counter_ns();e=parity_rows(T[pid])if mode=="gac-gaussian"else[]
    rootD=close(q,T[pid],e,C,mode=="gac-gaussian");h=search(rootD,T[pid],e,C,mode=="gac-gaussian")
    timing[mode].append((time.perf_counter_ns()-start)/1e6)
    assert h==bool(p0["fullSolutions"])
    cost[mode].update(C)
   if p0["family"]=="tseitin-charge-disjunction":assert p0["fullSolutions"]>0
  report[c]={"counts":dict(count),"cost":{k:dict(v)for k,v in cost.items()},"wallMs":{k:{"total":sum(v),"median":statistics.median(v)}for k,v in timing.items()},"sidecarSha256":sha(out)}
  overall.update(count);print(c,report[c],flush=True)
 o=root/"PARITY_GAUSSIAN_BASELINE.json";o.write_text(json.dumps({"scope":"Train-only; same canonical first unresolved variable and eager GAC, plus exact parity extraction/reduction and singleton closure. All added GAC/GF2 work charged; strong filter compared on every observed original survivor, no re-labeling or selection.","counts":dict(overall),"cohorts":report},indent=2)+"\n")
 print("PASS",sha(o),dict(overall),flush=True)
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("root",type=Path);a.add_argument("cohorts",nargs="+");q=a.parse_args();run(q.root,q.cohorts)

