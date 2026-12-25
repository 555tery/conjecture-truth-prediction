"""Synthetic-only preflight for each externally validated, frozen checkpoint.
Never reads test manifests or data. Caller owns checkpoint hash/lock verification.
"""
import collections
import numpy as np
from dynamic_graph_callback import FrozenDynamicPolicy
from benchmark_synthetic_cache import cases,groups
from native_exact_solver import NativeExact,next_var,exact_search

def audit_saved(saved,group_limit=8):
 stats=collections.Counter();arch=saved['arch'];S=list(cases())
 for _,ds,T in (S[0],S[18]):
  b=NativeExact(T);spec=dict(id='synthetic',domainSizes=ds,tables=[dict(scope=sc,allowedRows=R)for sc,R in T]);
  for mode in ('full','pairTieOnly'):
   re=FrozenDynamicPolicy.from_saved(saved,'reference',mode);ca=FrozenDynamicPolicy.from_saved(saved,'cached',mode)
   used=0
   for parent,rows in groups(ds,T):
    if len(rows)<2:continue
    i=next_var(parent);path=tuple(x for x in rows[0][0]if x[0]!=i);children=[(dict(p)[i],d)for p,d in rows];x=re(T,ds,parent,children,path,i,b);y=ca(T,ds,parent,children,path,i,b)
    np.testing.assert_array_equal(x,y);stats['scoreComparisons']+=len(x);stats['frontiers']+=1;used+=1
    if used>=group_limit:break
   re=FrozenDynamicPolicy.from_saved(saved,'reference',mode);ca=FrozenDynamicPolicy.from_saved(saved,'cached',mode);x=exact_search(spec,'callback',re);y=exact_search(spec,'callback',ca)
   assert (x['h'],x['work'],x['witness'],x['counts'])==(y['h'],y['work'],y['witness'],y['counts']);stats['recursiveParity']+=1
 return dict(stats)|{'architecture':arch,'scope':'pre-test synthetic fixtures, exact cached/reference scores and recursive order, no model fit'}
