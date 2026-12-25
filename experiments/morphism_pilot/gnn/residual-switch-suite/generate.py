"""Prospective residual-switch benchmark. No fit, no previous heldout data.
Input is an exact finite two-sort closed relational interpretation: constants
gate:D4 and x_i:Dq, fixed target relations R_i(g,x_a,x_b,x_c).
Condition on each complete gate choice; every tuple allowed is explicit.
The solver-label and model-visible files are intentionally separate.
"""
import argparse,collections,functools,hashlib,itertools,json,math,random,time
from pathlib import Path
import numpy as np
SEED=0x5C0F2A5E
GATES=4
FAMILIES=(
 ('train','bool-xor3',2,9,10,16),
 ('train','bool-nand3',2,9,10,16),
 ('validation','affine-latin3',3,8,8,12),
 ('test','balanced-nonfunctional4',4,8,8,12),
 ('test','non-group-latin5',5,9,9,12),
)
LATIN5=((0,1,2,3,4),(1,0,3,4,2),(2,3,4,0,1),(3,4,1,2,0),(4,2,0,1,3))
def j(x):return json.dumps(x,sort_keys=True,separators=(',',':'))
def digest(x):return hashlib.sha256(j(x).encode()).hexdigest()
def bits(x):return [i for i in range(x.bit_length()) if x>>i&1]
def perms_relabel(base,q,r):
 p=[r.sample(range(q),q) for _ in range(3)]
 return sorted(tuple(p[i][a] for i,a in enumerate(t)) for t in base)
def balanced4(r):
 # Four disjoint matchings, exact uniform single-coordinate marginal 4.
 while True:
  out=set()
  for _ in range(4):
   p=r.sample(range(4),4);s=r.sample(range(4),4)
   out.update((a,p[a],s[a]) for a in range(4))
  if len(out)==16 and any(len({(t[i],t[k]) for t in out})<16 for i,k in ((0,1),(0,2),(1,2))):
   return sorted(out)
def scopes_for(f,n,m,r):
 if f=='balanced-nonfunctional4':return [tuple(sorted((i,(i+1)%n,(i+3)%n))) for i in range(n)]
 if f=='non-group-latin5':return [(i,3+k,6+(i+k)%3) for i in range(3) for k in range(3)]
 return sorted(r.sample(list(itertools.combinations(range(n),3)),m))
def generate():
 cases=[]
 for fi,(split,f,q,n,m,count) in enumerate(FAMILIES):
  for k in range(count):
   r=random.Random(SEED+100000*fi+997*k)
   scopes=scopes_for(f,n,m,r)
   if split=='test':
    assert all(len(set(a)&set(b))<=1 for a,b in itertools.combinations(scopes,2))
   branches=[]
   for gate in range(GATES):
    tables=[]
    for scope in scopes:
     if f=='bool-xor3':base=[(a,b,a^b) for a,b in itertools.product(range(q),repeat=2)]
     elif f=='bool-nand3':base=[(a,b,1-(a&b)) for a,b in itertools.product(range(q),repeat=2)]
     elif f=='affine-latin3':base=[(a,b,(a+b)%q) for a,b in itertools.product(range(q),repeat=2)]
     elif f=='balanced-nonfunctional4':base=balanced4(r)
     else:base=[(a,b,LATIN5[a][b]) for a,b in itertools.product(range(q),repeat=2)]
     rows=perms_relabel(base,q,r)
     assert all(len({t[c] for t in rows})==q for c in range(3))
     if split=='test':assert all(len([t for t in rows if t[c]==v])==q for c in range(3) for v in range(q))
     tables.append(rows)
    branches.append(tables)
   # No selecting by labels. Remove no candidate for being easy. Duplicate exact branch signatures are flagged.
   d={'split':split,'family':f,'q':q,'n':n,'scopes':scopes,'gateTables':branches,'seed':SEED+100000*fi+997*k}
   d['id']=digest(d)[:24];cases.append(d)
 assert len({c['id'] for c in cases})==len(cases)
 return cases
def exact_tensor(q,n,scopes,tables):
 v=np.ones((q,)*n,dtype=bool)
 for scope,rows in zip(scopes,tables):
  t=np.zeros((q,)*3,dtype=bool);t[tuple(np.array(rows).T)]=True
  shape=[1]*n
  for i in scope:shape[i]=q
  v &= t.reshape(shape)
 return v
def solver(q,n,scopes,tables):
 arr=[np.asarray(rows,dtype=np.int32) for rows in tables]
 degrees=[sum(i in s for s in scopes) for i in range(n)]
 @functools.cache
 def gac(d):
  d=list(d)
  if not all(d):return None
  changed=True
  while changed:
   changed=False
   for scope,rows in zip(scopes,arr):
    ok=np.ones(len(rows),dtype=bool)
    for k,i in enumerate(scope):ok&=((d[i]>>rows[:,k])&1)!=0
    z=rows[ok]
    if not len(z):return None
    for k,i in enumerate(scope):
     w=int(np.bitwise_or.reduce(1<<z[:,k]))
     if w!=d[i]:assert w&d[i]==w;d[i]=w;changed=True
  return tuple(d)
 def next_var(d):
  return min((i for i,w in enumerate(d) if w.bit_count()>1),key=lambda i:(d[i].bit_count(),-degrees[i],i),default=None)
 @functools.cache
 def search(d):
  i=next_var(d)
  if i is None:return 1,1
  cost=1;children=[]
  for a in bits(d[i]):
   z=gac(d[:i]+(1<<a,)+d[i+1:]);cost+=1
   if z is not None:children.append(z)
  for z in children:
   h,c=search(z);cost+=c
   if h:return 1,cost
  return 0,cost
 return gac,next_var,search
def reduced(scopes,tables,d):
 return [[t for t in rows if all((d[i]>>t[k])&1 for k,i in enumerate(scope))] for scope,rows in zip(scopes,tables)]
def residual_scores(q,n,scopes,rows,d):
 # Equal information: all methods receive these exact residual domains and tables.
 local=sum(math.log(len(t)/math.prod(d[i].bit_count() for i in s)) for s,t in zip(scopes,rows))
 # Pairwise relational join density (all pairs, not just one overlap).
 pair=0.
 for ia,ib in itertools.combinations(range(len(scopes)),2):
  a,b=scopes[ia],scopes[ib];over=sorted(set(a)&set(b))
  if not over:continue
  A=collections.Counter(tuple(t[a.index(i)] for i in over) for t in rows[ia])
  B=collections.Counter(tuple(t[b.index(i)] for i in over) for t in rows[ib])
  c=sum(v*B[k] for k,v in A.items());den=math.prod(d[i].bit_count() for i in set(a)|set(b))
  if not c:return local,float('-inf'),0,float('-inf')
  pair+=math.log(c/den)
 # Exact path-consistency closure of binary projections; no use of global labels.
 P={(i,k):np.outer([(d[i]>>a)&1 for a in range(q)],[(d[k]>>a)&1 for a in range(q)]).astype(bool) for i in range(n) for k in range(n) if i!=k}
 for s,t in zip(scopes,rows):
  for a,b in itertools.permutations(range(3),2):
   z=np.zeros((q,q),dtype=bool)
   for v in t:z[v[a],v[b]]=True
   P[s[a],s[b]] &= z
 change=True
 while change:
  change=False
  for i,k in itertools.permutations(range(n),2):
   u=P[i,k]
   for l in range(n):
    if l!=i and l!=k:
     z=u & ((P[i,l].astype(np.uint8)@P[l,k].astype(np.uint8))>0)
     if not z.any():return local,pair,0,float('-inf')
     if not np.array_equal(u,z):P[i,k]=u=z;change=True
 pc=sum(math.log(P[i,k].sum()/(d[i].bit_count()*d[k].bit_count())) for i,k in itertools.combinations(range(n),2))
 return local,pair,1,pc
def graph(q,n,scopes,rows,d):
 # Explicit factor/value/tuple incidence, with residual candidate membership.
 # No node identifier or relation enumeration order is a learned attribute.
 nodes=[];edges=[]
 def N(kind):nodes.append({'kind':kind});return len(nodes)-1
 def E(a,b,r):edges.append([a,b,r])
 X=[N('variable') for _ in range(n)]
 V=[[N('value') for _ in range(q)] for _ in range(n)]
 for i in range(n):
  for a in range(q):
   if d[i]>>a&1:E(X[i],V[i][a],'survives')
   else:E(X[i],V[i][a],'excluded')
 for s,T in zip(scopes,rows):
  f=N('constraint')
  for k,i in enumerate(s):E(f,X[i],f'arg{k}')
  for t in T:
   r=N('allowed_tuple');E(f,r,'row')
   for k,i in enumerate(s):E(r,V[i][t[k]],f'coord{k}')
 return {'nodes':nodes,'edges':edges}
def stats(frontiers):
 out={}
 for group in ('train','validation','test'):
  for family in ['all']+[f for s,f,*_ in FAMILIES if s==group]:
   for depth in (0,1):
    g=[x for x in frontiers if x['split']==group and (family=='all' or x['family']==family) and x['depth']==depth]
    a=collections.Counter(frontiers=len(g),children=sum(len(x['children']) for x in g))
    for f in g:
     cs=f['children'];P=[c for c in cs if c['h']];N=[c for c in cs if not c['h']]
     a['mixed']+=bool(P and N);a['all_hit']+=bool(P and not N);a['all_fail']+=bool(N and not P);a['empty']+=not cs
     a['pn_pairs']+=len(P)*len(N);a['positives']+=len(P);a['negatives']+=len(N)
     for x,y in itertools.product(P,N):
      for s in ('local','pair','pc'):
       a[s+'_ties']+=abs(x[s]-y[s])<1e-10
       a[s+'_positive_higher']+=x[s]>y[s]+1e-10
     oracle=min((c['cost'] for c in P),default=sum(c['cost'] for c in N));a['oracle']+=oracle
     for name,key in [('unranked',lambda c:0),('local',lambda c:c['local']),('pair',lambda c:c['pair']),('pc',lambda c:(c['pc_ok'],c['pc'],c['pair']))]:
      cc=0
      for c in sorted(cs,key=key,reverse=True):
       cc+=c['cost']
       if c['h']:break
      a[name+'_cost']+=cc
     a['pc_rejected']+=sum(not c['pc_ok'] for c in cs)
    out[group+'/'+family+'/'+str(depth)]=dict(a)
 return out
def run(out):
 out.mkdir(parents=True,exist_ok=True)
 cases=generate();protocol={'seed':SEED,'families':FAMILIES,'gates':GATES,'depths':[0,1],'fixed_case_hashes':[c['id'] for c in cases],
 'selection':'All cases, all gate choices, all complete survivor children after one additional MRV split; no label selection.',
 'cross_split_audit':'Disjoint domain cardinalities q=2,3,4/5. Families held out wholesale; no previous test files read. Same switch construction means prototype-level relatedness; not a claim of semantic disjointness for arbitrary encodings.',
 'scope':'Finite marked relational theory interpretation of constants in fixed model into gate and value sorts. No general term-interpretation or Lean theorem-transport claims.'}
 (out/'PROTOCOL.json').write_text(json.dumps(protocol,indent=2)+'\n')
 (out/'cases.json').write_text(json.dumps(cases,indent=2)+'\n')
 fs=[];count=collections.Counter()
 with (out/'inputs.jsonl').open('w') as inp,(out/'labels.jsonl').open('w') as lab:
  for case in cases:
   q,n,scopes=case['q'],case['n'],case['scopes'];pid=case['id']
   base={k:case[k] for k in ('split','family')}
   root={'id':pid+':root','depth':0,**base,'children':[]}
   for gate,T in enumerate(case['gateTables']):
    gac,mrv,search=solver(q,n,scopes,T);full=exact_tensor(q,n,scopes,T);d=gac(((1<<q)-1,)*n);assert d==((1<<q)-1,)*n
    count['exact_assignments']+=q**n
    def child(id,u,t):
     R=reduced(scopes,T,u);h,c=search(u);truth=int(full[np.ix_(*(bits(v) for v in u))].any());assert h==truth
     local,pair,pc_ok,pc=residual_scores(q,n,scopes,R,u)
     if h:assert pc_ok and math.isfinite(pair)
     local=float(local);pair=pair if math.isfinite(pair) else -1e9;pc=pc if math.isfinite(pc) else -1e9
     inp.write(j({'id':id,'presentation':pid,'gate':gate,'depth':t,**base,'q':q,'domains':u,'scopes':scopes,'residualTables':R,'graph':graph(q,n,scopes,R,u)})+'\n')
     a={'id':id,'h':h,'cost':c,'local':local,'pair':pair,'pc_ok':pc_ok,'pc':pc}
     lab.write(j(a)+'\n');return a
    rid=pid+':'+str(gate);root['children'].append(child(rid,d,0))
    i=mrv(d);f={'id':rid+':v'+str(i),'depth':1,**base,'children':[]}
    if i is not None:
     for v in bits(d[i]):
      z=gac(d[:i]+(1<<v,)+d[i+1:]);count['gac_checks']+=1
      if z is not None:f['children'].append(child(rid+':v'+str(i)+'='+str(v),z,1))
    fs.append(f)
    gac.cache_clear();search.cache_clear()
   fs.append(root)
   print(case['family'],pid,[c['h'] for c in root['children']],flush=True)
 with (out/'frontiers.jsonl').open('w') as f:
  for x in fs:f.write(j(x)+'\n')
 summary={'protocol_sha256':digest(protocol),'cases':len(cases),'exact':dict(count),'duplicate_branch_signatures':sum(len(c['gateTables'])-len({digest(t) for t in c['gateTables']}) for c in cases),'summary':stats(fs)}
 (out/'SUMMARY.json').write_text(json.dumps(summary,indent=2)+'\n')
 print(json.dumps(summary,indent=2))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('out',type=Path);run(p.parse_args().out)
