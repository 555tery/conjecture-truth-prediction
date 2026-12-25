"""Occurrence-local extensional CSP graph; independent alias-isomorphism audit."""
import collections,itertools,random
def bits(mask):return [i for i in range(mask.bit_length()) if mask>>i&1]
def graph(ds,tables,partial,propagated,fractions,debug=False):
 ds=tuple(ds);propagated=tuple(propagated);partial=tuple(sorted(partial));tables=[(tuple(scope),tuple(tuple(row)for row in allowed))for scope,allowed in tables];fractions=tuple(fractions)
 assert len(ds)==len(propagated) and len(tables)==len(fractions)
 assert all(d>0 and 0<mask<(1<<d) for d,mask in zip(ds,propagated))
 assert len({i for i,_ in partial})==len(partial)
 assert all(0<=i<len(ds) and 0<=v<ds[i] and propagated[i]>>v&1 for i,v in partial)
 nodes=[];edges=[];keys=[]
 def N(key,tag,role,ar=0,extra=(),scalar=None):
  x=[0.]*32;x[tag]=1.;x[16+role]=1.;x[20+min(4,ar)]=1.
  for i in extra:x[i]=1.
  if scalar is not None:x[31]=float(scalar)
  keys.append(key);nodes.append(x);return len(nodes)-1
 def E(a,b,r):edges.append([a,b,r])
 S=N(('source',),0,0);T=N(('target',),0,1,0,(31,));sorts={}
 for d in sorted(set(ds)):
  q=N(('sort',d),1,1);E(T,q,0);sorts[d]=q
 variables=[];values=[]
 for i,d in enumerate(ds):
  q=N(('var',i),2,0);E(S,q,1);E(q,sorts[d],13);variables.append(q);vv=[]
  for value in range(d):
   v=N(('value',i,value),10,1);E(T,v,1);E(v,sorts[d],13);E(v,q,12);vv.append(v)
  values.append(vv)
 for f,(scope,allowed) in enumerate(tables):
  assert len(scope)>0 and len(set(scope))==len(scope)
  assert all(0<=i<len(ds) for i in scope)
  assert len(set(allowed))==len(allowed)
  assert all(len(row)==len(scope) and all(0<=v<ds[i] for i,v in zip(scope,row)) for row in allowed)
  assert 0<fractions[f]<=1
  relation=N(('relation',f),2,1,len(scope));E(T,relation,1)
  app=N(('factor',f),4,0,len(scope));E(S,app,2);E(app,relation,5)
  for i in scope:E(app,variables[i],6)
  for row in allowed:
   u=N(('tuple',f,tuple(sorted(zip(scope,row)))),11,1,len(scope));E(T,u,2);E(u,relation,5)
   for i,v in zip(scope,row):E(u,values[i][v],6)
  u=N(('support',f),13,2,scalar=fractions[f]);E(u,app,11)
 for i,v in partial:
  q=N(('assigned',i,v),6,2);E(q,variables[i],11);E(q,values[i][v],12)
 for i,mask in enumerate(propagated):
  for v in bits(mask):
   q=N(('option',i,v),12,2);E(q,variables[i],11);E(q,values[i][v],12)
 out={'nodes':nodes,'edges':edges}
 if debug:
  assert len(set(keys))==len(keys);out['debugKeys']=keys
 return out
def alias_check(ds,tables,partial,propagated,fractions,rng):
 n=len(ds);vo=list(range(n));rng.shuffle(vo);vmap={old:new for new,old in enumerate(vo)}
 valmap=[]
 for d in ds:
  p=list(range(d));rng.shuffle(p);valmap.append(p)
 fo=list(range(len(tables)));rng.shuffle(fo);fmap={old:new for new,old in enumerate(fo)}
 newtables=[]
 for f in fo:
  scope,rows=tables[f];co=list(range(len(scope)));rng.shuffle(co)
  rr=[tuple(valmap[scope[j]][row[j]]for j in co)for row in rows];rng.shuffle(rr)
  newtables.append((tuple(vmap[scope[j]]for j in co),rr))
 newds=[ds[i]for i in vo];newpartial=[(vmap[i],valmap[i][v])for i,v in partial]
 newprop=[sum(1<<valmap[i][v]for v in bits(propagated[i]))for i in vo];newfrac=[fractions[f]for f in fo]
 A=graph(ds,tables,partial,propagated,fractions,True);B=graph(newds,newtables,newpartial,newprop,newfrac,True)
 def key(k):
  t=k[0]
  if t in ("source","target","sort"):return k
  if t=="var":return(t,vmap[k[1]])
  if t in("value","assigned","option"):return(t,vmap[k[1]],valmap[k[1]][k[2]])
  if t in("relation","factor","support"):return(t,fmap[k[1]])
  if t=="tuple":return(t,fmap[k[1]],tuple(sorted((vmap[i],valmap[i][v])for i,v in k[2])))
  raise ValueError(k)
 Bidx={k:i for i,k in enumerate(B["debugKeys"])}
 perm=[Bidx[key(k)]for k in A["debugKeys"]]
 assert len(A["nodes"])==len(B["nodes"])and len(set(perm))==len(perm)
 assert all(A["nodes"][i]==B["nodes"][p]for i,p in enumerate(perm))
 assert collections.Counter((perm[a],perm[b],r)for a,b,r in A["edges"])==collections.Counter(map(tuple,B["edges"]))
 return True
