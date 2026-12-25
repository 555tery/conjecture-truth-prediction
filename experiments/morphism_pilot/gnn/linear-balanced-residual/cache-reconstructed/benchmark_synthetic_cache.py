"""Independent synthetic finite graph cache parity/benchmark. No prior data or labels."""
import argparse,collections,hashlib,itertools,json,math,random,statistics,time
from pathlib import Path
import numpy as np
import occurrence_graph,occurrence_pair_graph
from occurrence_graph_cache import OccurrenceGraphCache
SEED=775104

def bits(x):return [i for i in range(x.bit_length())if x>>i&1]
def gac(d,tables):
 d=list(d);change=True
 while change:
  change=False
  for sc,R in tables:
   rows=[r for r in R if all(d[i]>>v&1 for i,v in zip(sc,r))]
   if not rows:return None
   for j,i in enumerate(sc):
    m=sum(1<<v for v in set(r[j]for r in rows));q=d[i]&m
    if q!=d[i]:d[i]=q;change=True
 return tuple(d)

def cases():
 rng=random.Random(SEED)
 for k in range(6):
  q=3+k%2;n=6+k%3;ds=[q]*n;sc=sorted(set(tuple(sorted((i,(i+1)%n)))for i in range(n))|{(0,2),(1,3)})
  yield 'graph-coloring',ds,[(s,[(a,b)for a in range(q)for b in range(q)if a!=b])for s in sc]
 for k in range(6):
  q=3+k%2;n=7;ds=[q]*n;sc=sorted(rng.sample(list(itertools.combinations(range(n),3)),8));yield 'finite-latin',ds,[(s,[(a,b,(a+b+k)%q)for a in range(q)for b in range(q)])for s in sc]
 for k in range(6):
  n=8;ds=[2]*n;sc=sorted(rng.sample(list(itertools.combinations(range(n),3)),7));T=[(s,[r for r in itertools.product(range(2),repeat=3)if sum(r)%2==k%2])for s in sc];T.append(((0,),[(k%2,)]));yield 'boolean-parity',ds,T
 for k in range(6):
  n=7;ds=[2+(i+k)%3 for i in range(n)];T=[]
  for s in sorted(rng.sample(list(itertools.combinations(range(n),3)),7)):
   # ensure a fixed witness belongs to every table, no satisfiability outcome selection
   rows=[r for r in itertools.product(*(range(ds[i])for i in s))if r==(0,0,0)or rng.random()<.65];T.append((s,rows))
  yield 'heterogeneous-relation',ds,T
 yield 'unconstrained',[2,3,4],[]
 yield 'unary-only',[2,3,4],[((0,),[(0,),(1,)]),((1,),[(0,),(2,)])]

def groups(ds,T,depth=2):
 root=gac(tuple((1<<v)-1 for v in ds),T)
 if root is None:return []
 out=[]
 def walk(d,path,level):
  i=next((k for k,m in enumerate(d)if m.bit_count()>1),None)
  if i is None:return
  ch=[]
  for v in bits(d[i]):
   q=gac(d[:i]+(1<<v,)+d[i+1:],T)
   if q is not None:ch.append(((*path,(i,v)),q))
  if ch:out.append((d,ch))
  if level<depth:
   for path,q in ch:walk(q,path,level+1)
 walk(root,(),0);return out

def ref(version,ds,T,part,d):
 frac=[sum(all(d[i]>>v&1 for i,v in zip(sc,row))for row in R)/math.prod(d[i].bit_count()for i in sc)for sc,R in T];f=occurrence_graph.graph if version=='v2'else occurrence_pair_graph.graph;g=f(ds,T,part,d,frac);return dict(nodes=np.asarray(g['nodes'],np.float32),edges=np.asarray(g['edges'],np.int64))

def alias(ds,T,groups0,rng):
 p=rng.sample(range(len(ds)),len(ds));maps=[rng.sample(range(d),d)for d in ds];d2=[0]*len(ds)
 for i,j in enumerate(p):d2[j]=ds[i]
 t2=[]
 for sc,R in T:
  order=rng.sample(range(len(sc)),len(sc));rows=[tuple(maps[sc[j]][r[j]]for j in order)for r in R];rng.shuffle(rows);t2.append((tuple(p[sc[j]]for j in order),rows))
 rng.shuffle(t2)
 def dom(d):
  z=[0]*len(d)
  for i,j in enumerate(p):z[j]=sum(1<<maps[i][x]for x in bits(d[i]))
  return tuple(z)
 return d2,t2,[(dom(d),[(tuple((p[i],maps[i][v])for i,v in part),dom(q))for part,q in ch])for d,ch in groups0]

def main():
 a=argparse.ArgumentParser();a.add_argument('out',type=Path);a.add_argument('--repeats',type=int,default=3);v=a.parse_args();rng=random.Random(SEED);C=[];counts=collections.Counter();aliasChecks=collections.Counter();setup=0.;setupV2=0.
 for family,ds,T in cases():
  G=groups(ds,T);counts[family]+=len(G);counts['presentations']+=1
  t=time.perf_counter();cache=OccurrenceGraphCache(ds,T);setup+=time.perf_counter()-t;t=time.perf_counter();cv2=OccurrenceGraphCache(ds,T,False);setupV2+=time.perf_counter()-t;C.append((ds,T,G,cache,cv2))
  d2,t2,g2=alias(ds,T,G,rng);aliasCache=OccurrenceGraphCache(d2,t2)
  for (D,ch),(D2,ch2)in zip(G,g2):
   pv=cache.parent_view(D);pv2=aliasCache.parent_view(D2)
   for (part,q),(part2,q2)in zip(ch,ch2):
    counts['states']+=1
    for version in ('v2','v3'):
     x=ref(version,ds,T,part,q);y=ref(version,d2,t2,part2,q2)
     for c in (cache.graph(part,q,version),cache.graph(part,q,version,pv)):
      assert np.array_equal(x['nodes'],c['nodes'])and np.array_equal(x['edges'],c['edges']);counts[version+'OrderedParity']+=1
     if version=='v2':
      c=cv2.graph(part,q,version);assert np.array_equal(x['nodes'],c['nodes'])and np.array_equal(x['edges'],c['edges']);counts['v2OnlyParity']+=1
     for c in (aliasCache.graph(part2,q2,version),aliasCache.graph(part2,q2,version,pv2)):
      assert np.array_equal(y['nodes'],c['nodes'])and np.array_equal(y['edges'],c['edges']);aliasChecks[version]+=1
 modes=[(version,k)for version in ('v2','v3')for k in ('reference','static','incremental')]+[('v2','only')];timing={v+'/'+k:[]for v,k in modes};stateTiming={k:[]for k in timing}
 for rep in range(v.repeats):
  rng.shuffle(modes)
  for version,k in modes:
   t=time.perf_counter();tt=[]
   for ds,T,G,cache,cv2 in C:
    for D,ch in G:
     parent=cache.parent_view(D)if k=='incremental'else None
     for part,q in ch:
      st=time.perf_counter()
      if k=='reference':g=ref(version,ds,T,part,q)
      elif k=='only':g=cv2.graph(part,q,version)
      else:g=cache.graph(part,q,version,parent)
      tt.append(time.perf_counter()-st)
   name=version+'/'+k;timing[name].append(time.perf_counter()-t);stateTiming[name].extend(tt);print(name,rep,timing[name][-1],flush=True)
 out=dict(scope='new deterministic synthetic finite examples only, full exact GAC survivors depth<=2, no labels; NumPy float32 node/int64 edge array materialization; no inference/collation; static graph caches rebuilt once per presentation, parent view once per frontier',seed=SEED,counts=dict(counts),aliasParity=dict(aliasChecks),cacheSetupSeconds=setup,v2OnlySetupSeconds=setupV2,graphSourceSha256={f:hashlib.sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()for f in ('occurrence_graph.py','occurrence_pair_graph.py','occurrence_graph_cache.py')},results={k:dict(totalSeconds=tt,medianTotalSeconds=statistics.median(tt),medianStateSeconds=statistics.median(stateTiming[k]),p95StateSeconds=float(np.quantile(stateTiming[k],.95)),amortizedSecondsPerState=(statistics.median(tt)+(0 if k.endswith('reference')else setupV2 if k.endswith('only')else setup))/counts['states'])for k,tt in timing.items()})
 v.out.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
