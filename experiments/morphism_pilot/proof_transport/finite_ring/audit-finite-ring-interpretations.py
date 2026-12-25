
import argparse,collections,hashlib,itertools,json,math,random
from pathlib import Path
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def mm(a,b,n):
 c=0
 for i,j in itertools.product(range(n),repeat=2):
  v=sum(((a>>(i*n+k))&1)*((b>>(k*n+j))&1)for k in range(n))&1
  c|=v<<(i*n+j)
 return c
def rank(a,n):
 image=set()
 for x in range(1<<n):
  u=sum((((a>>(i*n)&x).bit_count())&1)<<i for i in range(n));image.add(u)
 return len(image).bit_length()-1
def gl(n):return math.prod((1<<n)-(1<<i)for i in range(n))
def gb(n,k):
 if not 0<=k<=n:return 0
 return math.prod((1<<n)-(1<<i)for i in range(k))//gl(k)
def comp(n,k):
 if k==1:
  if n>=1:yield (n,)
 else:
  for t in range(1,n-k+2):
   for r in comp(n-t,k-1):yield(t,*r)
def boolean_count(n,k):return sum(gl(n)//math.prod(gl(x)for x in r)for r in comp(n,k))
def audit_witness(c,S):
 w=c["witness"]
 if w is None:return 0
 I=w["basisImages"];vals=w["imageTable"];n=c["config"]["n"];d=S["dimension"];N=S["cardinality"];B=S["basisProducts"]
 assert len(set(vals))==N and len(I)==d
 for x in range(N):
  v=0
  for i in range(d):
   if x>>i&1:v^=I[i]
  assert vals[x]==v
 assert vals[0]==0 and vals[S["one"]]==sum(1<<(i*n+i)for i in range(n))
 for a,b in itertools.product(range(N),repeat=2):
  c0=0
  for i,j in itertools.product(range(d),repeat=2):
   if (a>>i)&(b>>j)&1:c0^=B[i][j]
  assert vals[c0]==mm(vals[a],vals[b],n) and vals[a^b]==vals[a]^vals[b]
 return N*N

def audit_case(c):
 S=c["config"]["source"];n=c["config"]["n"];k=c["config"]["k"];N=1<<(n*n);Id=sum(1<<(i*n+i)for i in range(n));family=c["family"];F=c["candidateData"];positive=c["counts"]["positive"];out={"sourcePairChecks":audit_witness(c,S)}
 if family=="boolean-product":
  D=[a for a in range(1,N)if mm(a,a,n)==a]
  assert D==[f["matrix"]for f in F]
  assert len(D)==sum(gb(n,r)*(1<<(r*(n-r)))for r in range(1,n+1))
  for f in F:
   ra=rank(f["matrix"],n);expect=boolean_count(n-ra,k-1) if n-ra else 0
   assert f["completions"]==expect and f["h"]==int(expect>0)==f["strongRankSurvives"]
  assert sum(f["completions"]for f in F)==positive==boolean_count(n,k)
  out.update(unaryChecks=N-1,rootChecks=len(F),exactCountingFormula=positive)
 elif family=="square-zero-radical":
  D=[a for a in range(1,N)if mm(a,a,n)==0];assert D==[f["matrix"]for f in F]
  assert len(D)==sum(gb(n,r)*gb(n-r,n-2*r)*gl(r)for r in range(1,n//2+1))
  A=[set()for _ in D]
  for i,j in itertools.combinations(range(len(D)),2):
   if mm(D[i],D[j],n)==0 and mm(D[j],D[i],n)==0:A[i].add(j);A[j].add(i)
  assert [hex(sum(1<<j for j in x))for x in A]==c["adjacencyBitsets"]
  ix={a:i for i,a in enumerate(D)};counts=[]
  for i,f in enumerate(F):
   h=len(A[i]) if k==2 else sum(len((A[i]&A[j])-{ix.get(D[i]^D[j],-1)})for j in A[i])
   assert h==f["completions"] and f["h"]==int(h>0)==f["strongAnnihilatorSurvives"]
   counts.append(h)
  unordered=sum(1 for i,j in itertools.combinations(range(len(D)),2)if j in A[i])if k==2 else sum(1 for i,j,l in itertools.combinations(range(len(D)),3)if j in A[i] and l in A[i] and l in A[j] and D[i]^D[j]!=D[l])
  assert unordered*math.factorial(k)==positive==sum(counts)
  out.update(unaryChecks=N-1,pairChecks=math.comb(len(D),2),independentUnorderedTuples=unordered,rootChecks=len(F))
 elif family=="truncated-polynomial":
  assert len(F)==N
  count=0
  for a,h in F:
   x=Id;prev=Id
   for _ in range(k):prev=x;x=mm(x,a,n)
   y=int(x==0 and prev!=0);assert y==h;count+=h
  assert count==positive
  # The only admissible Jordan types in fixed scope: regular or (3,1).
  exact=0 if k>n else gl(n)//(1<<(n-1)) if k==n else gl(n)//16
  assert count==exact
  out.update(unaryChecks=N,exactJordanCount=exact)
 else:raise ValueError(family)
 return out
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("root",type=Path);q=a.parse_args();report={}
 for split in ["train","validation"]:
  p=q.root/split/"LABEL_MANIFEST.json";M=json.loads(p.read_text());assert M["split"]==split
  for c in M["cases"]:
   r=audit_case(c);report[c["id"]]=r;print(c["id"],r,flush=True)
 f=q.root/"TRAIN_VALIDATION_INDEPENDENT_AUDIT.json";f.write_text(json.dumps({"scope":"No heldout labels or inputs read. Independent entrywise GF2 matrix products, exact group/Grassmann/Jordan formulas, unordered tuple enumeration, all-source-pair witness verification.","sourceSha256":sha(Path(__file__)),"cases":report,"trainManifestSha256":sha(q.root/"train/LABEL_MANIFEST.json"),"validationManifestSha256":sha(q.root/"validation/LABEL_MANIFEST.json")},indent=2)+"\n");print("PASS",sha(f))

