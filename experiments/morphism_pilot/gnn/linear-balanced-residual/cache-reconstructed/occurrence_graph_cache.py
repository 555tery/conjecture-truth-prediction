import itertools,math
import numpy as np
import occurrence_graph
class OccurrenceGraphCache:
 def __init__(self,ds,tables,include_pairs=True):
  self.include_pairs=include_pairs; self.ds=tuple(ds);self.tables=[(tuple(sc),tuple(map(tuple,R)))for sc,R in tables];F=len(tables);self.n=len(ds);self.F=F;full=tuple((1<<v)-1 for v in ds)
  frac=[len(R)/math.prod(ds[i]for i in sc)for sc,R in self.tables]
  g=occurrence_graph.graph(ds,self.tables,(),full,frac,True);keys=g['debugKeys'];ix={k:i for i,k in enumerate(keys)};N=next((i for i,k in enumerate(keys)if k[0]=='option'),len(keys));self.N=N
  self.staticX=np.asarray(g['nodes'][:N],dtype=np.float32);self.staticEdges=np.asarray([e for e in g['edges']if max(e[:2])<N],dtype=np.int64).reshape(-1,3)
  self.varNode=[ix['var',i]for i in range(len(ds))];self.valueNode=[tuple(ix['value',i,v]for v in range(d))for i,d in enumerate(ds)];self.supportNode=np.asarray([ix['support',f]for f in range(F)],np.int64)
  A=max((len(sc)for sc,R in self.tables),default=1);rowvars=[];rowbits=[];rowfactor=[];rowNodes=[];factorvars=[];pairFactor=[];pairVars=[];pairBits=[];pairEdges=[];edgePair=[];edgeRow=[];rowBase=0
  for f,(sc,R)in enumerate(self.tables):
   factorvars.append([*sc,*([self.n]*(A-len(sc)))])
   rowsNode=[ix['tuple',f,tuple(sorted(zip(sc,r)))]for r in R];rowNodes+=rowsNode
   for r in R:rowvars.append([*sc,*([self.n]*(A-len(sc)))]);rowbits.append([*(1<<v for v in r),*([1]*(A-len(sc)))]);rowfactor.append(f)
   for j,k in (itertools.combinations(range(len(sc)),2) if include_pairs else ()):
    u,v=sc[j],sc[k];lookup={}
    for t,r in enumerate(R):lookup.setdefault((r[j],r[k]),[]).append(t)
    for x,y in itertools.product(range(ds[u]),range(ds[v])):
     p=len(pairFactor);pairFactor.append(f);pairVars.append((u,v));pairBits.append((1<<x,1<<y))
     for dst,rel in ((ix['factor',f],11),(self.valueNode[u][x],14),(self.valueNode[v][y],14)):
      pairEdges.append((dst,rel));edgePair.append(p);edgeRow.append(-1)
     for t in lookup.get((x,y),[]):pairEdges.append((rowsNode[t],15));edgePair.append(p);edgeRow.append(rowBase+t)
   rowBase+=len(R)
  self.rowvars=np.asarray(rowvars,np.int64).reshape(-1,A);self.rowbits=np.asarray(rowbits,np.uint64).reshape(-1,A);self.rowfactor=np.asarray(rowfactor,np.int64);self.rowNodes=np.asarray(rowNodes,np.int64);self.factorvars=np.asarray(factorvars,np.int64).reshape(-1,A)
  self.pairFactor=np.asarray(pairFactor,np.int64);self.pairVars=np.asarray(pairVars,np.int64).reshape(-1,2);self.pairBits=np.asarray(pairBits,np.uint64).reshape(-1,2);self.pairEdges=np.asarray(pairEdges,np.int64).reshape(-1,2);self.edgePair=np.asarray(edgePair,np.int64);self.edgeRow=np.asarray(edgeRow,np.int64)
  self.dynamicVars=np.asarray([i for i,d in enumerate(ds)for v in range(d)],np.int64);self.dynamicBits=np.asarray([1<<v for d in ds for v in range(d)],np.uint64);self.dynVarNode=np.asarray([self.varNode[i]for i in self.dynamicVars],np.int64);self.dynValNode=np.asarray([self.valueNode[i][v]for i,d in enumerate(ds)for v in range(d)],np.int64)
  self.dynamicOffset=np.r_[0,np.cumsum(ds)]
 def parent_view(self,propagated):
  d=np.asarray([*propagated,1],np.uint64);good=np.all((d[self.rowvars]&self.rowbits)!=0,axis=1);active=np.all((d[self.pairVars]&self.pairBits)!=0,axis=1);keep=active[self.edgePair]&((self.edgeRow<0)|good[np.maximum(self.edgeRow,0)])
  return (d,np.flatnonzero(good),np.flatnonzero(active),np.flatnonzero(keep))
 def graph(self,partial,propagated,version='v3',parent=None):
  if version not in ('v2','v3'):raise ValueError('unknown version')
  if version=='v3'and not self.include_pairs:raise ValueError('v2-only cache')
  d=np.asarray([*propagated,1],np.uint64);assert len(d)==self.n+1
  size=np.asarray([int(m).bit_count()for m in d],np.int64);assert np.all(size>0)
  if parent is None:good=np.all((d[self.rowvars]&self.rowbits)!=0,axis=1)
  else:
   assert np.all((d&parent[0])==d);good=np.zeros(len(self.rowfactor),bool);idx=parent[1];good[idx]=np.all((d[self.rowvars[idx]]&self.rowbits[idx])!=0,axis=1)
  num=np.bincount(self.rowfactor[good],minlength=self.F);den=np.prod(size[self.factorvars],axis=1);assert np.all(num>0) and np.all(num<=den)
  opt=np.flatnonzero((d[self.dynamicVars]&self.dynamicBits)!=0);ass=np.asarray([int(self.dynamicOffset[i])+v for i,v in sorted(partial)],np.int64)
  ids=np.r_[ass,opt];dynamicN=len(ids);P=0
  if version=='v3':
   if parent is None:active=np.all((d[self.pairVars]&self.pairBits)!=0,axis=1)
   else:
    active=np.zeros(len(self.pairFactor),bool);idx=parent[2];active[idx]=np.all((d[self.pairVars[idx]]&self.pairBits[idx])!=0,axis=1)
   pairIds=np.flatnonzero(active);P=len(pairIds)
  X=np.zeros((self.N+dynamicN+P,32),np.float32);X[:self.N]=self.staticX;X[self.supportNode,31]=num/den
  if version=='v3':X[self.rowNodes,31]=good
  X[self.N:self.N+len(ass),6]=1;X[self.N+len(ass):self.N+dynamicN,12]=1;X[self.N:self.N+dynamicN,18]=1;X[self.N:self.N+dynamicN,20]=1
  E=np.empty((2*dynamicN,3),np.int64);E[:,0]=np.repeat(np.arange(self.N,self.N+dynamicN),2);E[0::2,1]=self.dynVarNode[ids];E[1::2,1]=self.dynValNode[ids];E[0::2,2]=11;E[1::2,2]=12
  if version=='v2':return {'nodes':X,'edges':np.concatenate((self.staticEdges,E))}
  if parent is None:ei=np.arange(len(self.edgePair))
  else:ei=parent[3]
  ep=self.edgePair[ei];er=self.edgeRow[ei];keep=ei[active[ep]&((er<0)|good[np.maximum(er,0)])];sup=keep[self.edgeRow[keep]>=0]
  count=np.bincount(self.edgePair[sup],minlength=len(active))[pairIds];fac=self.pairFactor[pairIds];var=self.pairVars[pairIds];other=den[fac]//(size[var[:,0]]*size[var[:,1]])
  Q=X[self.N+dynamicN:];Q[:,14]=1;Q[:,18]=1;Q[:,22]=1;Q[:,29]=count/num[fac];Q[:,30]=count/other
  rank=np.cumsum(active,dtype=np.int64)-1
  H=np.empty((len(keep),3),np.int64);H[:,0]=self.N+dynamicN+rank[self.edgePair[keep]];H[:,1:]=self.pairEdges[keep]
  return {'nodes':X,'edges':np.concatenate((self.staticEdges,E,H))}
