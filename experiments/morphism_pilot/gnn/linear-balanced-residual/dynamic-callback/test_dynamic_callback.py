"""Synthetic-only exact tensor/rank callback tests; Torch tests mandatory in CI, skipped locally if unavailable."""
import importlib.util,itertools,unittest
import numpy as np
from dynamic_graph_callback import sibling_inputs,tie_ordinal,FrozenDynamicPolicy,support_fractions
from occurrence_graph_cache import OccurrenceGraphCache
from native_exact_solver import NativeExact,exact_search,next_var,bits
from benchmark_synthetic_cache import cases,groups

class TestDynamic(unittest.TestCase):
 def test_exact_inputs_all_synthetic(self):
  n=0
  for _,ds,T in cases():
   b=NativeExact(T);cache=OccurrenceGraphCache(ds,T)
   for parent,rows in groups(ds,T):
    i=next_var(parent);path=tuple(x for x in rows[0][0]if x[0]!=i);children=[(dict(p)[i],d)for p,d in rows];assert all(support_fractions(T,d)==support_fractions(T,d,b)for _,d in children)
    for arch in ('v2','v3','v3context'):
     a=sibling_inputs(T,ds,parent,children,path,i,arch,None,b);c=sibling_inputs(T,ds,parent,children,path,i,arch,cache,b)
     self.assertEqual(a['keys'],c['keys']);self.assertEqual(a['base'],c['base'])
     for k in a['keys']:
      np.testing.assert_array_equal(a['raw'][k]['nodes'],c['raw'][k]['nodes']);np.testing.assert_array_equal(a['raw'][k]['edges'],c['raw'][k]['edges']);n+=1
  self.assertGreater(n,1000);print('exact sibling tensor parity comparisons',n)
 def test_pair_tie_semantics(self):
  self.assertEqual(tie_ordinal([1.,1.,0.],[.2,.3,99.],[0,1,2]),[2.,3.,1.]);self.assertEqual(tie_ordinal([1.,1.,0.],[.3,.3,99.],[0,1,2]),[3.,3.,1.])
 def test_native_callback_dummy(self):
  # Deterministic no-model score as plumbing test only.
  for _,ds,T in list(cases())[:4]:
   s=dict(id='synthetic',domainSizes=ds,tables=[dict(scope=sc,allowedRows=R)for sc,R in T]);
   def run(cached):
    cache=OccurrenceGraphCache(ds,T)if cached else None
    def fn(t,ds,p,ch,path,i,b):
     d=sibling_inputs(t,ds,p,ch,path,i,'v3',cache,b);return [float(d['raw'][k]['nodes'][:,31].sum())+d['base'][k]for k in d['keys']]
    return exact_search(s,'callback',fn)
   x=run(False);y=run(True);self.assertEqual(x['h'],y['h']);self.assertEqual(x['work'],y['work']);self.assertEqual(x['witness'],y['witness']);self.assertEqual(x['counts'],y['counts'])
 @unittest.skipUnless(importlib.util.find_spec('torch') is not None,'CPU Torch is required for actual policy parity; run in CI')
 def test_seeded_torch_exact_scores_and_orders(self):
  import torch,diverse_gnn_adapter as a
  torch.set_num_threads(1);torch.use_deterministic_algorithms(True);torch.manual_seed(17)
  for arch in ('mlp','v2','v3','v3context'):
   m=a.make_model(arch,133 if arch=='mlp'else None).eval();mu=np.zeros(133)if arch=='mlp'else None;sd=np.ones(133)if arch=='mlp'else None
   # Test exact model outputs (not trained) over heterogeneous live sibling sets and native recursive search.
   for _,ds,T in [list(cases())[0],list(cases())[18]]:
    spec=dict(id='synthetic',domainSizes=ds,tables=[dict(scope=sc,allowedRows=R)for sc,R in T]);b=NativeExact(T)
    for policy in ('full','pairTieOnly'):
     re=FrozenDynamicPolicy(m,arch,mu,sd,'reference',policy);ca=FrozenDynamicPolicy(m,arch,mu,sd,'cached',policy)
     for parent,rows in groups(ds,T):
      i=next_var(parent);path=tuple(x for x in rows[0][0]if x[0]!=i);children=[(dict(p)[i],d)for p,d in rows]
      if len(children)<2:continue
      x=re(T,ds,parent,children,path,i,b);y=ca(T,ds,parent,children,path,i,b);np.testing.assert_array_equal(x,y)
     re=FrozenDynamicPolicy(m,arch,mu,sd,'reference',policy);ca=FrozenDynamicPolicy(m,arch,mu,sd,'cached',policy)
     x=exact_search(spec,'callback',re);y=exact_search(spec,'callback',ca);self.assertEqual((x['h'],x['work'],x['witness'],x['counts']),(y['h'],y['work'],y['witness'],y['counts']))
if __name__=='__main__':unittest.main()
