"""Compiled feature-equivalent C++17 backend. Train/frozen model unchanged."""
import ctypes as C
import math
from fractions import Fraction
from pathlib import Path
import numpy as np

class CompiledFeatures:
 def __init__(self,tables,library=None):
  lib=C.CDLL(str(library or Path(__file__).with_name('post_gac_features.so')))
  self.fn=lib.post_gac_extract;self.fn.restype=C.c_int
  ptr=lambda t:np.ctypeslib.ndpointer(dtype=t,ndim=1,flags='C_CONTIGUOUS')
  self.scalarFn=lib.post_gac_scalar;self.scalarFn.restype=C.c_int;self.scalarFn.argtypes=[C.c_int,ptr(np.uint64),C.c_int,ptr(np.int32),ptr(np.int32),ptr(np.int32),ptr(np.uint8),ptr(np.float64)]
  self.countFn=lib.post_gac_counts;self.countFn.restype=C.c_int;self.countFn.argtypes=[C.c_int,ptr(np.uint64),C.c_int,ptr(np.int32),ptr(np.int32),ptr(np.int32),ptr(np.uint8),ptr(np.uint64),ptr(np.uint64)]
  self.fn.argtypes=[C.c_int,ptr(np.uint64),ptr(np.uint64),C.c_int,C.c_int,ptr(np.int32),ptr(np.int32),ptr(np.int32),ptr(np.uint8),ptr(np.float64)]
  so=[0];ro=[0];sc=[];vals=[];nvals=0
  for scope,rows in tables:
   x=np.asarray(rows,dtype=np.int64)
   if x.ndim!=2 or len(scope)!=x.shape[1] or not len(scope) or np.any(x<0) or np.any(x>=64) or len(set(scope))!=len(scope):raise ValueError('unsupported local table')
   sc.extend(scope);so.append(len(sc));vals.append(x.ravel().astype(np.uint8));nvals+=x.size;ro.append(nvals)
  self.n=len(so)-1;self.sc=np.array(sc,np.int32);self.so=np.array(so,np.int32);self.ro=np.array(ro,np.int32);self.rows=np.concatenate(vals) if vals else np.empty(0,np.uint8)
 def __call__(self,domains,parent_domains=None,assigned=()):
  d=np.asarray(domains,dtype=np.uint64);p=np.asarray(domains if parent_domains is None else parent_domains,dtype=np.uint64)
  if len(d)!=len(p):raise ValueError('domain length mismatch')
  out=np.empty(131,np.float64);ret=self.fn(len(d),d,p,len(set(assigned)),self.n,self.so,self.sc,self.ro,self.rows,out)
  if ret:raise ValueError('invalid post-GAC state (compiled check %d)'%ret)
  return out,float(out[8])

 def scalar(self,domains):
  d=np.asarray(domains,dtype=np.uint64);out=np.empty(1,np.float64);ret=self.scalarFn(len(d),d,self.n,self.so,self.sc,self.ro,self.rows,out)
  if ret:raise ValueError('invalid post-GAC scalar state')
  return float(out[0])

 def exact_priority(self,domains):
  d=np.asarray(domains,dtype=np.uint64);a=np.empty(self.n,np.uint64);b=np.empty(self.n,np.uint64);ret=self.countFn(len(d),d,self.n,self.so,self.sc,self.ro,self.rows,a,b)
  if ret:raise ValueError('invalid post-GAC count state')
  aa=list(map(int,a));bb=list(map(int,b));return Fraction(math.prod(aa),math.prod(bb)),sum(math.log(x/y)for x,y in zip(aa,bb))
