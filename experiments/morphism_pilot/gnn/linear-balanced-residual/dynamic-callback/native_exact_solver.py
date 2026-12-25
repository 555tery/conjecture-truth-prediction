"""Shared native GAC + verified DFS. Rankers see only surviving domains and input tables.
All exact propagation probes including speculative rank lookahead are charged.
"""
import ctypes as C,time,collections,math
from pathlib import Path
import numpy as np
from compiled_pair_factor import CompiledPair

class NativeExact(CompiledPair):
 def __init__(self,tables):
  super().__init__(tables);lib=C.CDLL(str(Path(__file__).with_name('native_gac_impl.so')));self.gacFn=lib.native_gac;self.gacFn.restype=C.c_int
  ptr=lambda t:np.ctypeslib.ndpointer(dtype=t,ndim=1,flags='C_CONTIGUOUS');self.gacFn.argtypes=[C.c_int,ptr(np.uint64),C.c_int,ptr(np.int32),ptr(np.int32),ptr(np.int32),ptr(np.uint8),ptr(np.uint64),ptr(np.uint64)]
 def propagate(self,d):
  d=np.asarray(d,np.uint64);out=np.empty(len(d),np.uint64);probes=np.empty(1,np.uint64);ret=self.gacFn(len(d),d,self.n,self.so,self.sc,self.ro,self.rows,out,probes)
  if ret<0:raise ValueError('bad native GAC schema')
  return (tuple(map(int,out)) if ret else None,int(probes[0]))

def next_var(d):return next((i for i,x in enumerate(d)if x.bit_count()>1),None)
def bits(x):return [i for i in range(x.bit_length())if x>>i&1]

def exact_search(spec,mode='scalar',callback=None,probe_cap=4,probe_depth=2):
 # Entire presentation setup included in total wall time. Callback receives only label-free spec.
 # No metadata is passed to callback except explicit arrays, not IDs/family/outcomes.
 t0=time.perf_counter();tables=[(tuple(t['scope']),tuple(map(tuple,t['allowedRows'])))for t in spec['tables']];b=NativeExact(tables);sets=[(s,set(T))for s,T in tables];ds=tuple(spec['domainSizes'])
 counts=collections.Counter();elapsed=collections.Counter();prefetch={}
 def filter_(d,lookahead=False):
  st=time.perf_counter();q,p=b.propagate(d);dt=time.perf_counter()-st;elapsed['filter']+=dt;counts['gacCalls']+=1;counts['tableProbes']+=p
  if lookahead:counts['lookaheadGacCalls']+=1;counts['lookaheadTableProbes']+=p;elapsed['lookaheadFilter']+=dt
  return q
 def expand(d,lookahead=False):
  i=next_var(d)
  if i is None:return []
  cs=[]
  for v in bits(d[i]):
   q=filter_(d[:i]+(1<<v,)+d[i+1:],lookahead)
   if q is not None:cs.append((v,q))
  return cs
 def pair(d):
  score,base,corr,p,z=b.pair(d);counts['pairJoins']+=p;counts['zeroJointScores']+=z;return score
 def rank_look(q,depth):
  # At most four exact probes per ranked candidate, only at observed parent depths 0..2.
  # Cache only immediate GAC survivors, never labels/proof/DFS outcome. If branch is visited,
  # the natural expansion consumes its already computed exact children; rejected ones not rerun.
  i=next_var(q)
  if i is None:return (2,0.,0.,0.)
  current=pair(q)
  if depth>probe_depth or q[i].bit_count()>probe_cap:return (1,current,0.,current)
  if q not in prefetch:
   prefetch[q]=expand(q,True);counts['lookaheadExpansions']+=1
  else:counts['lookaheadCacheHits']+=1
  children=prefetch[q]
  if not children:return (0,-1e9,0.,current)
  # Best child exact pair support; fraction of surviving domain candidates and original score tie-break.
  # This is not a probability, only a deterministic lookahead statistic.
  best=max(pair(v)for _,v in children);return (1,best,len(children)/q[i].bit_count(),current)
 def dfs(d,path):
  counts['expansions']+=1;i=next_var(d)
  if i is None:
   w=tuple(x.bit_length()-1 for x in d)
   if not all(tuple(w[j]for j in s)in T for s,T in sets):raise AssertionError('leaf independent exact verifier failed')
   counts['verifiedLeaves']+=1;return w
  # Only lookahead can fill this; no memoized global SAT/UNSAT.
  if d in prefetch:cs=prefetch.pop(d);counts['prefetchConsumed']+=1
  else:cs=expand(d)
  if len(cs)>1 and mode!='grammar':
   st=time.perf_counter();priorFilter=elapsed['filter']
   if mode=='scalar':score=[(round(b.scalar(q),12),)for _,q in cs]
   elif mode=='exact-scalar':score=[(b.exact_priority(q)[0],)for _,q in cs]
   elif mode=='pair':score=[(round(pair(q),12),)for _,q in cs]
   elif mode=='probe-pair':score=[rank_look(q,len(path))for _,q in cs]
   elif mode=='callback':
    if callback is None:raise ValueError('callback missing')
    vals=callback(tables,ds,d,[(j,q)for j,q in cs],tuple(path),i,b)
    if len(vals)!=len(cs):raise ValueError('rank callback changed survivor count')
    score=[(round(float(v),12),)for v in vals]
    if any(not math.isfinite(float(v[0]))for v in score):raise ValueError('nonfinite rank')
   else:raise ValueError('unknown mode '+mode)
   dt=time.perf_counter()-st;elapsed['rankingInclusive']+=dt;elapsed['rankingExclusive']+=dt-(elapsed['filter']-priorFilter);counts['rankedStates']+=len(cs);counts['rankedFrontiers']+=1
   # Tuple components descend; deterministic ascending candidate order ties.
   cs=[v for _,v in sorted(zip(score,cs),key=lambda p:(tuple(-u for u in p[0]),p[1][0]))]
  for v,q in cs:
   w=dfs(q,[*path,(i,v)])
   if w is not None:return w
  return None
 setup=time.perf_counter()-t0;st=time.perf_counter();root=filter_(tuple((1<<v)-1 for v in ds));w=None if root is None else dfs(root,[]);wall=time.perf_counter()-st
 # Compare label only out of score/search path, optional. Never use count to guide search.
 expected=spec.get('fullSolutions')
 if expected is not None:assert bool(expected)==(w is not None)
 return dict(id=spec.get('id'),h=int(w is not None),witness=w,work=counts['expansions']+counts['gacCalls']-1,counts=dict(counts),seconds=dict(elapsed)|{'setup':setup,'wall':wall,'wallIncludingSetup':wall+setup},unusedPrefetch=len(prefetch))
