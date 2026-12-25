"""Frozen dynamic CSP graph policy. No labels or family supplied to ranker.
The caller creates a new callback per presentation and calls native_exact_solver.exact_search.
"""
from types import SimpleNamespace
import collections,math,time
import numpy as np
import occurrence_graph,occurrence_pair_graph
from occurrence_graph_cache import OccurrenceGraphCache

ARCHES=('mlp','v2','v3','v3context')

def support_fractions(tables,d,backend=None):
 if backend is None:
  return tuple(sum(all(d[i]>>v&1 for i,v in zip(sc,r))for r in rows)/math.prod(d[i].bit_count()for i in sc)for sc,rows in tables)
 q=np.asarray(d,np.uint64);a=np.empty(backend.n,np.uint64);b=np.empty(backend.n,np.uint64)
 if backend.countFn(len(q),q,backend.n,backend.so,backend.sc,backend.ro,backend.rows,a,b):raise ValueError('invalid post-GAC counts')
 return tuple(int(x)/int(y)for x,y in zip(a,b))

def sibling_inputs(tables,ds,parent,children,path,variable,arch,cache=None,backend=None):
 """All siblings included in full-frontier normalization and context, no truth/cost.
 Cached and reference graph representations have identical ordered float32/int64 arrays.
 """
 if arch not in ARCHES:raise ValueError(arch)
 keys=[f'sibling-{i}'for i in range(len(children))];assert keys and len({v for v,_ in children})==len(children)
 fractions=[support_fractions(tables,d,backend)for _,d in children];b=np.asarray([sum(math.log(v)for v in f)for f in fractions]);z=(b-b.mean())/max(.25,float(b.std()));base=dict(zip(keys,z))
 raw={};scalar={}
 for k,(candidate,d),f,zz in zip(keys,children,fractions,z):
  part=tuple(sorted((*path,(variable,candidate))))
  if arch=='mlp':
   # Use the exact same original Python feature function as frozen training; no rounding approximation.
   from post_gac_residual import post_gac_features
   x,s=post_gac_features(d,tables,parent,[i for i,v in part]);assert abs(s-sum(math.log(v)for v in f))<1e-10
   scalar[k]=np.r_[x,zz,len(children)]
  else:
   version='v2'if arch=='v2'else 'v3'
   if cache is None:
    g=(occurrence_graph.graph if version=='v2'else occurrence_pair_graph.graph)(ds,tables,part,d,f)
    raw[k]={'nodes':np.asarray(g['nodes'],np.float32),'edges':np.asarray(g['edges'],np.int64).reshape(-1,3)}
   else:raw[k]=cache.graph(part,d,version)
 return dict(keys=keys,base=base,scalar=scalar,raw=raw)

def tie_ordinal(primary,learned,candidates):
 # Exactly the adapter tie_only ordering: pair score rounded 12, learned score rounded12,
 # stable ascending original candidate. Equal tuple retains equal ordinal score.
 order=sorted(range(len(candidates)),key=lambda i:(-round(float(primary[i]),12),-round(float(learned[i]),12),candidates[i]));out=[0.]*len(candidates);last=None;rank=0
 for j,i in enumerate(order):
  val=(round(float(primary[i]),12),round(float(learned[i]),12))
  if val!=last:rank=len(order)-j;last=val
  out[i]=float(rank)
 return out

def tensor_graph(record,key,torch,graph_model):
 x=torch.from_numpy(record['nodes']);e=torch.from_numpy(record['edges']);assert x.dtype==torch.float32 and e.dtype==torch.int64 and x.shape[1]==32
 role_bits=x[:,graph_model.ROLE_START:graph_model.ROLE_START+graph_model.ROLE_COUNT]
 assert bool(torch.isfinite(x).all()) and bool(((role_bits==0)|(role_bits==1)).all()) and bool((role_bits.sum(1)==1).all())
 roles=role_bits.argmax(dim=1)
 if e.numel():assert int(e[:,:2].min())>=0 and int(e[:,:2].max())<len(x) and int(e[:,2].min())>=0 and int(e[:,2].max())<graph_model.RELATIONS
 return graph_model.Graph(key,'','inference',x,e,roles,None)

class FrozenDynamicPolicy:
 def __init__(self,model,arch,mu=None,sd=None,implementation='cached',policy='full'):
  if implementation not in ('cached','reference')or policy not in ('full','pairTieOnly'):raise ValueError('invalid policy')
  import torch,graph_model,diverse_gnn_adapter as adapter
  self.torch=torch;self.graph_model=graph_model;self.adapter=adapter;self.model=model.eval();self.arch=arch;self.mu=mu;self.sd=sd;self.implementation=implementation;self.policy=policy;self.cache=None;self.bound=None;self.times=collections.Counter();self.counts=collections.Counter()
 @classmethod
 def from_saved(cls,saved,implementation='cached',policy='full'):
  import diverse_gnn_adapter as adapter
  arch=saved['arch'];assert saved['encoding']==adapter.ENCODING and arch in ARCHES
  mu=None if saved['mean']is None else saved['mean'].detach().cpu().numpy();sd=None if saved['std']is None else saved['std'].detach().cpu().numpy()
  model=adapter.make_model(arch,None if mu is None else len(mu));model.load_state_dict(saved['state_dict'],strict=True);return cls(model,arch,mu,sd,implementation,policy)
 def __call__(self,tables,ds,parent,children,path,variable,backend):
  self.counts['frontiers']+=1;self.counts['siblingStates']+=len(children);candidates=[v for v,_ in children]
  if self.policy=='pairTieOnly':
   st=time.perf_counter();primary=[backend.pair(d)[0]for _,d in children];self.times['pairSeconds']+=time.perf_counter()-st
   # If no primary ties, no model can affect the order: skip the entire group. If any tie exists,
   # score ALL siblings (mandatory for v3context and full-frontier normalization).
   if len(set(round(float(x),12)for x in primary))==len(primary):
    self.counts['skippedNoPairTieFrontiers']+=1;self.counts['skippedNoPairTieStates']+=len(children);return tie_ordinal(primary,[0.]*len(children),candidates)
  if self.implementation=='cached'and self.arch!='mlp':
   if self.bound is None:
    st=time.perf_counter();self.cache=OccurrenceGraphCache(ds,tables,include_pairs=self.arch!='v2');self.bound=(tables,tuple(ds));self.times['cacheSetupSeconds']+=time.perf_counter()-st
   elif tables is not self.bound[0]or tuple(ds)!=self.bound[1]:raise ValueError('one callback per presentation required')
  st=time.perf_counter();data=sibling_inputs(tables,ds,parent,children,path,variable,self.arch,self.cache,backend);self.times['buildSeconds']+=time.perf_counter()-st
  keys=data['keys'];g=SimpleNamespace(children=[SimpleNamespace(id=k)for k in keys]);group=[g]
  st=time.perf_counter();graphs={}
  for k,v in data['raw'].items():graphs[k]=tensor_graph(v,k,self.torch,self.graph_model)
  self.times['tensorSeconds']+=time.perf_counter()-st
  inp={'base':data['base'],'scalar':data['scalar'],'graphs':graphs if self.arch=='v2'else {},'graphs_v3':graphs if self.arch in ('v3','v3context')else {}}
  st=time.perf_counter()
  with self.torch.no_grad():s,_=self.adapter.score(self.model,self.arch,inp,group,keys,self.mu,self.sd);scores=s.detach().cpu().tolist()
  self.times['collationAndModelSeconds']+=time.perf_counter()-st;self.counts['inferredStates']+=len(keys)
  if not all(math.isfinite(float(x))for x in scores):raise ValueError('nonfinite frozen score')
  return tie_ordinal(primary,scores,candidates) if self.policy=='pairTieOnly'else scores
