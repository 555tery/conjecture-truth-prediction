"""Diagnostic exact symbolic alternatives. No model fitting. Decisions are
verified against preexisting independent exhaustive labels. Timing is local,
not a matched recursive-model benchmark."""
import collections,itertools,json,math,time,importlib.util,sys
from pathlib import Path
import numpy as np
p=Path(sys.argv[1])
spec=importlib.util.spec_from_file_location('suite',p.parent/'generate.py')
s=importlib.util.module_from_spec(spec);spec.loader.exec_module(s)
labels={r['id']:r for r in map(json.loads,(p/'labels.jsonl').open())}
def eliminate(q,d,scopes,rows):
 n=len(d);F=[];cellops=0;peak=0;history=[]
 for i,mask in enumerate(d):F.append(((i,),np.array([bool(mask>>a&1)for a in range(q)])))
 for scope,T in zip(scopes,rows):
  a=np.zeros((q,)*len(scope),dtype=bool)
  for t in T:a[tuple(t)]=True
  F.append((tuple(scope),a))
 alive=set(range(n))
 while alive:
  adj={i:set() for i in alive}
  for z,_ in F:
   for i in z:adj[i].update(set(z)-{i})
  def key(i):
   nei=adj[i];fill=sum(b not in adj[a] for a,b in itertools.combinations(nei,2))
   return fill,len(nei),i
  i=min(alive,key=key);alive.remove(i);bag=[f for f in F if i in f[0]];F=[f for f in F if i not in f[0]]
  z=tuple(sorted(set.union(*(set(v) for v,_ in bag))))
  a=np.ones((q,)*len(z),dtype=bool);peak=max(peak,a.size)
  for v,b in bag:
   shape=[1]*len(z)
   for k in v:shape[z.index(k)]=q
   a &= b.reshape(shape);cellops+=a.size
  w=a.any(axis=z.index(i));cellops+=a.size
  if not w.any():return 0,None,cellops,peak
  history.append((i,z,a));v=tuple(k for k in z if k!=i)
  if v:F.append((v,w))
 assignment={}
 for i,z,a in reversed(history):
  u=tuple(slice(None) if k==i else assignment[k] for k in z)
  assignment[i]=int(np.flatnonzero(a[u])[0])
 assert all(d[i]>>assignment[i]&1 for i in range(n))
 assert all(tuple(assignment[i] for i in v) in {tuple(t)for t in T}for v,T in zip(scopes,rows))
 return 1,assignment,cellops,peak
def affine(q,scopes,rows,n):
 # Every q=2 or 3 affine Latin is x*c0+y*c1+z*c2 = rhs.
 mat=[]
 for v,T in zip(scopes,rows):
  ts=set(map(tuple,T));sol=None
  for a,b in itertools.product(range(1,q),repeat=2):
   for c in range(q):
    u={(x,y,(a*x+b*y+c)%q) for x,y in itertools.product(range(q),repeat=2)}
    if ts==u:sol=a,b,c;break
   if sol:break
  if not sol:return None
  a,b,c=sol;r=[0]*(n+1);r[v[0]]=a;r[v[1]]=b;r[v[2]]=q-1;r[-1]=(-c)%q;mat.append(r)
 k=0
 for i in range(n):
  piv=next((j for j in range(k,len(mat)) if mat[j][i]),None)
  if piv is None:continue
  mat[k],mat[piv]=mat[piv],mat[k];v=pow(mat[k][i],-1,q);mat[k]=[(x*v)%q for x in mat[k]]
  for j in range(k+1,len(mat)):
   v=mat[j][i];mat[j]=[(x-v*y)%q for x,y in zip(mat[j],mat[k])]
  k+=1
 return int(not any(not any(r[:-1]) and r[-1] for r in mat))
summary=collections.defaultdict(collections.Counter)
timing={}
for r in map(json.loads,(p/'inputs.jsonl').open()):
 if r['depth']!=0:continue
 q,d,scopes,R=r['q'],tuple(r['domains']),r['scopes'],r['residualTables'];n=len(d)
 t=time.perf_counter();h,w,cells,peak=eliminate(q,d,scopes,R);te=time.perf_counter()-t
 assert h==labels[r['id']]['h']
 t=time.perf_counter();gac,mrv,search=s.solver(q,n,scopes,R);root=gac(d);hh,c=search(root);td=time.perf_counter()-t
 assert hh==h and c==labels[r['id']]['cost']
 a=summary[r['family']];a['branches']+=1;a['positive']+=h;a['bucket_cells']+=cells;a['peak_bucket_cells']=max(a['peak_bucket_cells'],peak);a['bucket_ms']+=1000*te;a['dfs_ms']+=1000*td
 if r['family'] in ('bool-xor3','affine-latin3'):
  a['gaussian_checks']+=1;assert affine(q,scopes,R,n)==h
 timing[r['id']]=(1000*te,1000*td,h)
for f in map(json.loads,(p/'frontiers.jsonl').open()):
 if f['depth']!=0:continue
 a=summary[f['family']]
 for method,i in [('bucket',0),('dfs',1)]:
  for c in f['children']:
   a[method+'_first_ms']+=timing[c['id']][i]
   if c['h']:break
res={'scope':'Root only, local Python process, exact bucket elimination includes certificate assignment recovery; no comparison to graph ranker wall time. Both methods same unranked gate order. Gaussian exact solvability control for affine languages.', 'families':dict(summary)}
(p/'STRONG_EXACT_DIAGNOSTIC.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res,indent=2))
