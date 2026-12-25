"""Recursive pair-factor comparator on frozen residual suite. Fixed policy, post hoc diagnostic only."""
import argparse,collections,importlib.util,json,math,random,statistics,time
from pathlib import Path
import numpy as np
p=Path(__file__).with_name("residual-pair-factor.py")
spec=importlib.util.spec_from_file_location("residual_pair_factor",p);pf=importlib.util.module_from_spec(spec);spec.loader.exec_module(pf)

def solve(spec,mode):
 setup_start=time.perf_counter()
 tables=[(tuple(q["scope"]),tuple(map(tuple,q["allowedRows"])))for q in spec["tables"]]
 maskrows=[(sc,np.asarray(rows,dtype=np.int64),1<<np.asarray(rows,dtype=np.int64))for sc,rows in tables]
 counts=collections.Counter();elapsed=collections.Counter();root_rank=None
 def filt(dom):
  t=time.perf_counter();d=list(dom);changed=True;counts["gacCalls"]+=1
  while changed:
   changed=False
   for sc,rows,masks in maskrows:
    counts["tableProbes"]+=1;valid=np.ones(len(rows),bool)
    for j,k in enumerate(sc):valid&=(masks[:,j]&d[k])!=0
    if not valid.any():elapsed["filter"]+=time.perf_counter()-t;return None
    sel=masks[valid]
    for j,k in enumerate(sc):
     q=d[k]&int(np.bitwise_or.reduce(sel[:,j]));assert q
     if q!=d[k]:d[k]=q;changed=True
  elapsed["filter"]+=time.perf_counter()-t;return tuple(d)
 def scalar(d):
  s=0.
  for sc,rows,masks in maskrows:
   ok=np.ones(len(rows),bool)
   for j,k in enumerate(sc):ok&=(masks[:,j]&d[k])!=0
   num=int(ok.sum());den=math.prod(d[k].bit_count()for k in sc);assert num
   s+=math.log(num/den)
  return s
 def pair(d):
  dom=tuple(tuple(i for i in range(q.bit_length())if (q>>i)&1)for q in d)
  s,b,c,p,z,_=pf.score(tables,dom,False);counts["overlapPairsScored"]+=p;counts["zeroJointScored"]+=z
  return s
 def dfs(d,depth=0):
  nonlocal root_rank
  counts["expansions"]+=1
  i=next((k for k,m in enumerate(d)if m.bit_count()>1),None)
  if i is None:
   w=tuple(v.bit_length()-1 for v in d)
   assert all(tuple(w[k]for k in sc)in set(rows)for sc,rows in tables)
   return w
  ch=[]
  for j in range(d[i].bit_length()):
   if d[i]>>j&1:
    q=filt(d[:i]+(1<<j,)+d[i+1:])
    if q is not None:ch.append((j,q))
  if len(ch)>1 and mode!="grammar":
   t=time.perf_counter()
   ss=[scalar(q)for j,q in ch]if mode=="symbolic"else[pair(q)for j,q in ch]
   elapsed["ranking"]+=time.perf_counter()-t;counts["rankedStates"]+=len(ch);counts["rankedFrontiers"]+=1
   ch=[v for _,v in sorted(zip(ss,ch),key=lambda p:(-p[0],p[1][0]))]
  for rank,(j,q) in enumerate(ch,1):
   w=dfs(q,depth+1)
   if w is not None:
    if depth==0:root_rank=rank
    return w
  return None
 start=time.perf_counter();setup=start-setup_start
 root=filt(tuple((1<<v)-1 for v in spec["domainSizes"]));w=None if root is None else dfs(root)
 wall=time.perf_counter()-start;assert bool(spec["fullSolutions"])==(w is not None)
 return {"id":spec["id"],"h":int(w is not None),"rootFirstHitRank":root_rank,"work":counts["expansions"]+counts["gacCalls"]-1,
         "counts":dict(counts),"seconds":dict(elapsed)|{"wall":wall,"setup":setup,"wallIncludingSetup":wall+setup}}
def main(path,out,repeats):
 M=json.loads(path.read_text());specs=[q for q in M["presentations"]if q["split"]=="test"];assert specs
 rng=random.Random(49279);report=collections.defaultdict(list)
 for r in range(repeats):
  modes=["grammar","symbolic","pair"];rng.shuffle(modes)
  for mode in modes:
   rows=[solve(q,mode)for q in specs];report[mode].append(rows)
   print(mode,r,"work",sum(x["work"]for x in rows),"wall",sum(x["seconds"]["wall"]for x in rows),flush=True)
 ref={x["id"]:x["h"]for x in report["grammar"][0]}
 for rr in report.values():
  for rows in rr:
   assert {x["id"]:x["h"]for x in rows}==ref
   assert [x["work"]for x in rows]==[x["work"]for x in rr[0]]
 result={"scope":"post hoc diagnostic of predeclared pair-overlap formula on immutable matched residual test. Same eager GAC, least unresolved canonical variable, stable candidate index tie; no fitting or change to candidates/filter. Python NumPy filter, Python pair joins.",
         "repeats":repeats,"methods":{}}
 for mode,rr in report.items():
  sums=lambda key:[sum(x["seconds"].get(key,0.)for x in rows)for rows in rr]
  c=collections.Counter()
  for x in rr[0]:c.update(x["counts"])
  ranks=[x["rootFirstHitRank"]for x in rr[0]if x["h"]and x["rootFirstHitRank"] is not None]
  result["methods"][mode]={"totalWork":sum(x["work"]for x in rr[0]),"counts":dict(c),"rootFirstHit1":sum(r==1 for r in ranks),"rootTieRankMean":statistics.mean(ranks),"rootCases":len(ranks),"wallSeconds":sums("wall"),"filterSeconds":sums("filter"),"rankingSeconds":sums("ranking"),"wallIncludingSetupSeconds":sums("wallIncludingSetup"),"perPresentation":rr[0]}
 out.write_text(json.dumps(result,indent=2)+"\n")
 print(json.dumps({k:{a:b for a,b in v.items()if a!="perPresentation"}for k,v in result["methods"].items()},indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("manifest",type=Path);a.add_argument("output",type=Path);a.add_argument("--repeats",type=int,default=3);q=a.parse_args();main(q.manifest,q.output,q.repeats)
