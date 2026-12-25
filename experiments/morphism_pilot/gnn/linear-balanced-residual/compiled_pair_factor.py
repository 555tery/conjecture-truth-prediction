"""Same exact pair-overlap correction as independent baseline, compiled CPU."""
import ctypes as C
from pathlib import Path
import numpy as np
from compiled_post_gac import CompiledFeatures
class CompiledPair(CompiledFeatures):
 def __init__(self,tables):
  super().__init__(tables);lib=C.CDLL(str(Path(__file__).with_name('compiled_pair_factor_native.so')));self.pairFn=lib.pair_score;self.pairFn.restype=C.c_int
  ptr=lambda t:np.ctypeslib.ndpointer(dtype=t,ndim=1,flags='C_CONTIGUOUS');self.pairFn.argtypes=[C.c_int,ptr(np.uint64),C.c_int,ptr(np.int32),ptr(np.int32),ptr(np.int32),ptr(np.uint8),ptr(np.float64),ptr(np.int32)]
 def pair(self,domains):
  d=np.asarray(domains,np.uint64);out=np.empty(3,np.float64);stats=np.empty(2,np.int32);ret=self.pairFn(len(d),d,self.n,self.so,self.sc,self.ro,self.rows,out,stats)
  if ret:raise ValueError('invalid post-GAC pair state')
  return (*map(float,out),int(stats[0]),bool(stats[1]))
