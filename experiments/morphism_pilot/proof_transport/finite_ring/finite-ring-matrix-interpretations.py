
import argparse,collections,functools,hashlib,itertools,json,math,time
from pathlib import Path
VERSION="finite-ring-matrix-interpretations-v1"
CATALOG={
 "train":[dict(id="BP2-M3",family="boolean-product",k=2,n=3),dict(id="BP3-M3",family="boolean-product",k=3,n=3),dict(id="BP3-M4",family="boolean-product",k=3,n=4),
          dict(id="SR2-M3",family="square-zero-radical",k=2,n=3),dict(id="SR2-M4",family="square-zero-radical",k=2,n=4),dict(id="SR3-M3",family="square-zero-radical",k=3,n=3),dict(id="SR3-M4",family="square-zero-radical",k=3,n=4)],
 "validation":[dict(id="TP3-M3",family="truncated-polynomial",k=3,n=3),dict(id="TP3-M4",family="truncated-polynomial",k=3,n=4),dict(id="TP4-M3",family="truncated-polynomial",k=4,n=3),dict(id="TP4-M4",family="truncated-polynomial",k=4,n=4)],
 "test":[dict(id="QP222",family="quadratic-quiver",blocks=[2,2,2],n=6),dict(id="QP232",family="quadratic-quiver",blocks=[2,3,2],n=7)]
}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def eye(n):return sum(1<<(i*n+i)for i in range(n))
def mm(a,b,n):
 mask=(1<<n)-1;c=0
 for i in range(n):
  row=(a>>(i*n))&mask;v=0
  for j in bits(row):v^=(b>>(j*n))&mask
  c|=v<<(i*n)
 return c
def rank(a,n):
 piv={}
 for i in range(n):
  x=(a>>(i*n))&((1<<n)-1)
  while x:
   k=x.bit_length()-1
   if k in piv:x^=piv[k]
   else:piv[k]=x;break
 return len(piv)
def mpow(a,k,n):
 z=eye(n)
 for _ in range(k):z=mm(z,a,n)
 return z
def src_ring(c):
 fam=c["family"];k=c.get("k")
 if fam=="boolean-product":
  d=k;one=(1<<k)-1;B=[[1<<i if i==j else 0 for j in range(d)]for i in range(d)];power=1
 elif fam=="square-zero-radical":
  d=k+1;one=1;B=[[1<<j if i==0 else 1<<i if j==0 else 0 for j in range(d)]for i in range(d)];power=2
 elif fam=="truncated-polynomial":
  d=k;one=1;B=[[1<<(i+j) if i+j<d else 0 for j in range(d)]for i in range(d)];power=k
 elif fam=="quadratic-quiver":
  d=9;one=7;B=[[0]*d for _ in range(d)];power=3
  endpoints=[(0,0),(1,1),(2,2),(0,1),(0,1),(1,2),(1,2),(0,2),(0,2)]
  for i,(u,v)in enumerate(endpoints):
   B[u][i]=1<<i;B[i][v]=1<<i
  for i,j,k0 in [(3,5,7),(4,6,7),(3,6,8),(4,5,8)]:B[i][j]=1<<k0
 else:raise ValueError(fam)
 return dict(dimension=d,cardinality=1<<d,zero=0,one=one,basisProducts=B,transportPower=power)
def smul(a,b,S):
 v=0;B=S["basisProducts"]
 for i in bits(a):
  for j in bits(b):v^=B[i][j]
 return v
def spow(a,k,S):
 b=S["one"]
 for _ in range(k):b=smul(b,a,S)
 return b
def map_image(a,I):
 x=0
 for i in bits(a):x^=I[i]
 return x
def independent(I):
 piv={}
 for a in I:
  x=a
  while x:
   i=x.bit_length()-1
   if i in piv:x^=piv[i]
   else:piv[i]=x;break
  if not x:return False
 return True
def ring_audit(S):
 d=S["dimension"];m=S["cardinality"]
 # Bilinearity of table guarantees distributivity and reduces associativity to basis triples.
 for i,j,k in itertools.product(range(d),repeat=3):
  a,b,c=1<<i,1<<j,1<<k
  assert smul(smul(a,b,S),c,S)==smul(a,smul(b,c,S),S)
 assert all(smul(S["one"],a,S)==smul(a,S["one"],S)==a for a in range(m))
 assert all(spow(smul(a,a,S)^a,S["transportPower"],S)==0 for a in range(m))
def make_prelabel(root):
 root.mkdir(parents=True,exist_ok=True);records={}
 for split,cs in CATALOG.items():
  P=root/split;P.mkdir(exist_ok=True);f=P/"PRELABEL.json"
  if f.exists():raise RuntimeError("immutable prelabel")
  cases=[]
  for c in cs:
   S=src_ring(c);ring_audit(S);k=c.get("k");fam=c["family"]
   grammar={"matrices":"All F2 matrices in numeric row-major bit order, no planted image or solved candidate supplied.","requireInjective":True,"unknownBasisImages":k-1 if fam=="boolean-product"else k if fam=="square-zero-radical"else 1 if fam=="truncated-polynomial"else 4}
   if fam=="boolean-product":grammar["soundUnary"]="nonzero idempotent generators; final basis image I xor sum of assigned projections"
   elif fam=="square-zero-radical":grammar["soundUnary"]="nonzero square-zero radical generators; unit image identity; pair products zero and F2 independence"
   elif fam=="truncated-polynomial":grammar["soundUnary"]="generator nilpotence index exactly k (necessary and sufficient for faithful map)"
   else:grammar.update(matrices="All nonzero rectangular arrow blocks in fixed vertex decomposition; diagonal idempotents canonical by conjugation for prescribed ranks",soundUnary="nonzero arrow images, unknown 4 arrows; no target witness supplied",relations="AC=BD and AD=BC, path images nonzero and independent, two arrows in each layer independent")
   cases.append(dict(**c,split=split,source=S,grammar=grammar))
  f.write_text(json.dumps({"version":VERSION,"split":split,"selection":"All listed fixed scope cases, family-disjoint; no candidate outcomes inspected, no renaming augmentation. Source ring-law and source-identity audit only.", "cases":cases},indent=2)+"\n")
  records[split]={"sha256":sha(f),"cases":len(cases),"families":sorted(set(c["family"]for c in cases))}
  print(split,records[split],flush=True)
 g=root/"PRELABEL_FREEZE.json";g.write_text(json.dumps({"version":VERSION,"sourceSha256":sha(Path(__file__)),"splits":records,"scope":"No matrix candidate labels; only source ring laws and source identity checked by exact finite arithmetic."},indent=2)+"\n");print("FREEZE",sha(g))
def prove_map(S,I,n):
 assert independent(I);assert map_image(S["one"],I)==eye(n)
 d=S["dimension"];m=S["cardinality"];B=S["basisProducts"]
 for i,j in itertools.product(range(d),repeat=2):assert mm(I[i],I[j],n)==map_image(B[i][j],I)
 vals=[map_image(a,I)for a in range(m)];assert len(set(vals))==m
 # Independent all-source-pair verifier, no basis-product shortcut.
 for a,b in itertools.product(range(m),repeat=2):
  assert vals[a^b]==vals[a]^vals[b]
  assert vals[smul(a,b,S)]==mm(vals[a],vals[b],n)
 for a in vals:assert mpow(mm(a,a,n)^a,S["transportPower"],n)==0
 return vals

def candidate_case(c):
 S=c["source"];fam=c["family"];n=c["n"];k=c["k"];N=1<<(n*n);Id=eye(n);stats=collections.Counter();start=time.perf_counter_ns();witness=None;front=[];adj=[]
 if fam=="truncated-polynomial":
  for A in range(N):
   a=Id;p=[]
   for j in range(k):
    p.append(a);a=mm(a,A,n);stats["matrixProducts"]+=1
   hit=int(a==0 and p[-1]!=0)
   stats["rawCandidates"]+=1;stats["positive"]+=hit
   if hit and witness is None:witness=p
   # label unary faithfulness; count exact verification time; no arbitrary threshold.
   front.append([A,hit])
 elif fam=="boolean-product":
  D=[]
  for a in range(1,N):
   stats["matrixProducts"]+=1
   if mm(a,a,n)==a:D.append(a)
  stats["unarySurvivors"]=len(D);stats["rawCandidates"]=N
  for i,a in enumerate(D):
   if k==2:
    q=Id^a;h=int(q!=0);ok=[q]if h else[];stats["positive"]+=h
   else:
    ok=[]
    for b in D:
     stats["matrixProducts"]+=1
     if mm(a,b,n):continue
     stats["matrixProducts"]+=1
     if mm(b,a,n):continue
     q=Id^a^b
     if q:ok.append(b)
    h=int(bool(ok));stats["positive"]+=len(ok)
   strong=int(rank(a,n)<=(n-(k-1)))
   assert h==strong,(c,a,h,strong)
   front.append({"matrix":a,"h":h,"completions":len(ok),"strongRankSurvives":strong})
   if h and witness is None:witness=[a,Id^a]if k==2 else[a,ok[0],Id^a^ok[0]]
  stats["frontierMixed"]=int(any(x["h"]for x in front)and any(not x["h"]for x in front))
 elif fam=="square-zero-radical":
  D=[]
  for a in range(1,N):
   stats["matrixProducts"]+=1
   if mm(a,a,n)==0:D.append(a)
  stats["unarySurvivors"]=len(D);stats["rawCandidates"]=N
  ix={a:i for i,a in enumerate(D)};A=[0]*len(D)
  for i,a in enumerate(D):
   for j in range(i+1,len(D)):
    b=D[j];stats["matrixProducts"]+=1
    if mm(a,b,n):continue
    stats["matrixProducts"]+=1
    if mm(b,a,n):continue
    A[i]|=1<<j;A[j]|=1<<i
  for i,a in enumerate(D):
   if k==2:
    valid=A[i];count=valid.bit_count();b0=next(bits(valid),None);sol=[a,D[b0]]if count else None
   else:
    count=0;sol=None
    for j in bits(A[i]):
     possible=A[i]&A[j];p=ix.get(a^D[j])
     if p is not None:possible&=~(1<<p)
     count+=possible.bit_count();stats["bitsetIntersections"]+=1
     if sol is None and possible:sol=[a,D[j],D[next(bits(possible))]]
   h=int(count>0);stats["positive"]+=count
   # Strong exact structural extension criterion via independent candidate subspace:
   # common radical products zero implies all images lie in Hom(V/U,U) for suitable U; enumerate common U of dimension <= n.
   ra=rank(a,n);strong=int(any(t*(n-t)>=k for t in range(ra,n-ra+1)))
   assert h==strong,(c,a,h,strong)
   front.append({"matrix":a,"h":h,"completions":count,"rank":ra,"strongAnnihilatorSurvives":strong})
   if h and witness is None:witness=[Id,*sol]
  adj=[hex(x)for x in A]
  stats["frontierMixed"]=int(any(x["h"]for x in front)and any(not x["h"]for x in front))
 else:raise RuntimeError("heldout quiver labels not implemented in training stage")
 elapsed=(time.perf_counter_ns()-start)/1e6
 proof=None
 if witness is not None:
  vals=prove_map(S,witness,n);proof={"basisImages":witness,"imageTable":vals,"fullSourcePairChecks":S["cardinality"]**2,"transportCheckedAllSource":S["cardinality"]}
 return {"id":c["id"],"split":c["split"],"family":fam,"config":c,"candidateData":front,"adjacencyBitsets":adj,"counts":dict(stats),"witness":proof,"algorithmMs":elapsed}
def run_labels(root,split):
 assert split in ("train","validation")
 P=root/split;f=P/"PRELABEL.json";F=json.loads((root/"PRELABEL_FREEZE.json").read_text());assert F["splits"][split]["sha256"]==sha(f)
 out=P/"LABEL_MANIFEST.json";assert not out.exists();cs=json.loads(f.read_text())["cases"];res=[]
 for c in cs:
  z=candidate_case(c);res.append(z);print(c["id"],z["counts"],"witness",bool(z["witness"]),flush=True)
 out.write_text(json.dumps({"version":VERSION,"split":split,"prelabelSha256":sha(f),"cases":res,"scope":"Exact finite source-ring representation map; complete bound candidate grammar, unary sound filters, faithful positive witnesses checked by all source pairs. This is not a real Mathlib temporal benchmark."},indent=2)+"\n");print("LABEL",sha(out))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("stage",choices=["prelabel","label"]);a.add_argument("root",type=Path);a.add_argument("--split",choices=["train","validation"]);q=a.parse_args()
 if q.stage=="prelabel":make_prelabel(q.root)
 else:assert q.split;run_labels(q.root,q.split)

