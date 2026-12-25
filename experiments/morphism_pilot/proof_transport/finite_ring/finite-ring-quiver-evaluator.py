
import argparse,collections,hashlib,importlib.util,itertools,json,time
from pathlib import Path
p=Path(__file__).with_name("finite-ring-matrix-interpretations.py");spec=importlib.util.spec_from_file_location("rep",p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

def rect(a,b,r,k,c):
 out=0
 for i in range(r):
  v=0
  for j in m.bits((a>>(i*k))&((1<<k)-1)):v^=(b>>(j*c))&((1<<c)-1)
  out|=v<<(i*c)
 return out
def block(a,r,c,u,v,n):
 out=0
 for i in range(r):
  for j in m.bits((a>>(i*c))&((1<<c)-1)):out|=1<<((u+i)*n+v+j)
 return out
def nullspace(rows,width):
 piv={};xors=0
 for a in rows:
  while a:
   k=a.bit_length()-1
   if k in piv:a^=piv[k];xors+=1
   else:piv[k]=a;break
 free=[j for j in range(width)if j not in piv]
 for y in range(1<<len(free)):
  x=sum(1<<free[i]for i in m.bits(y))
  for j,a in sorted(piv.items()):
   if (a&x).bit_count()%2:x|=1<<j
  yield x,xors,len(piv)
def image_witness(c,a,b,u,v,p,q):
 d0,d1,d2=c["blocks"];n=c["n"];offs=[0,d0,d0+d1]
 I=[sum(1<<((o+i)*n+o+i)for i in range(d))for o,d in zip(offs,[d0,d1,d2])]
 I += [block(a,d0,d1,offs[0],offs[1],n),block(b,d0,d1,offs[0],offs[1],n),block(u,d1,d2,offs[1],offs[2],n),block(v,d1,d2,offs[1],offs[2],n),block(p,d0,d2,offs[0],offs[2],n),block(q,d0,d2,offs[0],offs[2],n)]
 S=c["source"];vals=m.prove_map(S,I,n)
 return {"basisImages":I,"imageTable":vals,"fullSourcePairChecks":S["cardinality"]**2,"transportCheckedAllSource":S["cardinality"]}
def candidate(c):
 r,k,s=c["blocks"];wa=r*k;wb=k*s;A=1<<wa;B=1<<wb;M=B-1
 # Sound preservation of path constraints; precompute exact rectangular multiplication, not ground-truth labels.
 t=time.perf_counter_ns();P=[[rect(a,u,r,k,s)for u in range(B)]for a in range(A)];build=(time.perf_counter_ns()-t)/1e6
 stats=collections.Counter();front=[];root=[];witness_tuple=None;times={"direct":0,"linear":0}
 # A,B,C,D all nonzero, within each parallel-arrow pair distinct (required by injectivity).
 for a in range(1,A):
  total=0;goodB=0
  for b in range(1,A):
   if a==b:continue
   first=None;valid=[];checks=0;t=time.perf_counter_ns()
   for u in range(1,B):
    p=P[a][u];q=P[b][u]
    for v in range(1,B):
     if u==v:continue
     checks+=1
     if p==P[b][v] and q==P[a][v] and p and q and p!=q:
      valid.append((u,v))
      if first is None:first=checks
   times["direct"]+=time.perf_counter_ns()-t;stats["completeTupleCandidates"]+=checks;stats["directFirstHitWork"]+=first if first is not None else checks
   # Two simultaneous equations in the 2*wb unknown bits of C,D.
   t=time.perf_counter_ns();cols=[]
   for j in range(wb):
    cols.append(P[a][1<<j] | (P[b][1<<j]<<(r*s)))
   for j in range(wb):
    cols.append(P[b][1<<j] | (P[a][1<<j]<<(r*s)))
   rows=[sum(((x>>i)&1)<<j for j,x in enumerate(cols))for i in range(2*r*s)]
   linear=[];xs=0;rr=0;nullcount=0
   for x,xs,rr in nullspace(rows,2*wb):
    nullcount+=1;u=x&M;v=x>>wb
    if not u or not v or u==v:continue
    p=P[a][u];q=P[b][u];assert p==P[b][v] and q==P[a][v]
    if p and q and p!=q:linear.append((u,v))
   times["linear"]+=time.perf_counter_ns()-t
   assert set(valid)==set(linear),(c,a,b)
   stats["gaussianRows"]+=len(rows);stats["gaussianRowXors"]+=xs;stats["nullspaceCandidates"]+=nullcount;stats["positiveMaps"]+=len(valid);stats["pairFrontiers"]+=1
   if valid:
    goodB+=1;total+=len(valid)
    if witness_tuple is None:
     u,v=valid[0];witness_tuple=(a,b,u,v,P[a][u],P[b][u])
   front.append({"a":a,"b":b,"h":int(bool(valid)),"completions":len(valid),"directTuples":checks,"directFirstHitCost":first if first is not None else checks,"nullspaceDimension":2*wb-rr,"nullspaceCandidates":nullcount,"gaussianRowXors":xs})
  root.append({"a":a,"h":int(goodB>0),"positiveB":goodB,"completions":total})
 S=c["source"];proof=None if witness_tuple is None else image_witness(c,*witness_tuple)
 stats["rootMixed"]=int(any(x["h"]for x in root)and any(not x["h"]for x in root));stats["mixedAfterA"]=sum(0<x["positiveB"]<A-2 for x in root)
 return {"id":c["id"],"split":"test","family":c["family"],"config":c,"counts":dict(stats),"matrixProductPrecompute":A*B,"precomputeMs":build,"wallMs":{k:v/1e6 for k,v in times.items()},"witness":proof,"firstRoot":root,"secondFrontier":front,"scope":"All finitely specified unknown arrow blocks; linear solver independently compared with direct full tuple enumeration; faithful maps verified on all source pairs. Vertex idempotents fixed up to simultaneous conjugation for prescribed ranks."}
def run(root,lock):
 assert len(lock)==40 and all(c in "0123456789abcdef"for c in lock)
 P=root/"test";pre=P/"PRELABEL.json";F=json.loads((root/"PRELABEL_FREEZE.json").read_text());assert F["splits"]["test"]["sha256"]==m.sha(pre)
 o=P/"LABEL_MANIFEST.json";assert not o.exists()
 res=[]
 for c in json.loads(pre.read_text())["cases"]:
  z=candidate(c);res.append(z);print(c["id"],z["counts"],flush=True)
 o.write_text(json.dumps({"version":m.VERSION,"split":"test","checkpointLock":lock,"prelabelSha256":m.sha(pre),"evaluatorSha256":m.sha(Path(__file__)),"cases":res},indent=2)+"\n")
 print(m.sha(o))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("root",type=Path);a.add_argument("--checkpoint-lock",required=True);q=a.parse_args();run(q.root,q.checkpoint_lock)

