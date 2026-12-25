import gzip,json,itertools,collections,random,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1] if len(sys.argv)>1 else '.')
with open(p/'constructor-graphs-metadata.json') as f:M=json.load(f)
problems={v['id']:v for v in M['problems']}
assert len(problems)==M['counts']['problems']
counts=collections.Counter(); ids=set()
def check_type(t,ops,ctx):
 tag,i,*rest=t
 if tag=='v':
  assert ctx[i]==rest[0]
  return rest[0]
 op=ops[i]
 assert [check_type(x,ops,ctx) for x in rest]==op['input']
 return op['output']
def make_ops(v):
 sorts=v['sorts'];ops=v['targetOps']
 def fresh(s,i,pos=''):
  t=sorts[s]
  if isinstance(t,str):return ('V',i,s,pos)
  return ('P',fresh(sorts.index(t[0]),i,pos+'0'),fresh(sorts.index(t[1]),i,pos+'1'))
 def ev(t,env):
  tag,i,*rest=t
  if tag=='v':return env[i]
  args=tuple(ev(x,env) for x in rest)
  what=ops[i]['kind']
  if what=='pair':return ('P',*args)
  if what=='first':return args[0][1]
  if what=='second':return args[0][2]
  return ('C',i,*args)
 return fresh,ev
def support(t):
 if t[0]=='V':return {t[1]}
 return set().union(*(support(x) for x in t[(1 if t[0]=='P' else 2):]))
def varsort(t,ctx):
 if t[0]=='v':assert ctx.setdefault(t[1],t[2])==t[2]
 else:
  for x in t[2:]:varsort(x,ctx)
def deps(t):
 if t[0]=='v':return set()
 return {t[1]}.union(*(deps(x) for x in t[2:]))
for v in problems.values():
 fresh,ev=make_ops(v)
 for st in v['states']:
  fixed=dict(v['forcedAssignments']);m=dict(st['assignments'])
  assert all(m.get(i)==d for i,d in fixed.items())
  free=set(i for i,cs in enumerate(v['candidates']) if len(cs)>1)
  assert free.intersection(m) and free.difference(m)
 for sig,cs,ND in zip(v['sourceOps'],v['candidates'],v['nondeg']):
  env=tuple(fresh(s,i) for i,s in enumerate(sig['input']))
  normal=[]
  for t,d in zip(cs,ND):
   assert check_type(t,v['targetOps'],sig['input'])==sig['output']
   w=ev(t,env);normal.append(w)
   assert bool(d)==(len(sig['input'])==2 and support(w)=={0,1})
  assert len(normal)==len(set(normal))
 for a,b in v['targetAxioms']:
  ctx={};varsort(a,ctx);varsort(b,ctx)
  env={i:fresh(s,i) for i,s in ctx.items()}
  assert check_type(a,v['targetOps'],ctx)==check_type(b,v['targetOps'],ctx)
  assert ev(a,env)==ev(b,env)
 for q in v['sourceAxioms']:
  ctx={};varsort(q['lhs'],ctx);varsort(q['rhs'],ctx)
  assert check_type(q['lhs'],v['sourceOps'],ctx)==check_type(q['rhs'],v['sourceOps'],ctx)
with gzip.open(p/'constructor-graphs.jsonl.gz','rt') as f:
 for line in f:
  d=json.loads(line);q,k=d['id'].rsplit('-',1);assert d['id'] not in ids;ids.add(d['id'])
  assert d['family']=='equational-free-constructor-products' and d['split']=='train' and d['label']==problems[q]['states'][int(k)]['label']
  assert all(len(v)==32 and set(v)<={0,1} and sum(v[16:19])==1 and sum(v[20:25])==1 for v in d['nodes'])
  N=len(d['nodes']);assert all(0<=a<N and 0<=b<N and 0<=r<16 for a,b,r in d['edges'])
  counts[d['label']]+=1
print('Structural validation:',len(problems),len(ids),dict(counts),flush=True)
rng=random.Random(9943)
groups=collections.defaultdict(list)
for v in problems.values():groups[v['target']].append(v)
test=[]
for vs in groups.values():
 for label in [0,1]:test.extend(rng.sample([v for v in vs if v['rootLabel']==label],1))
audited=0;total_complete=0
for v in test:
 C=v['candidates'];A=v['sourceAxioms'];ND=v['nondeg'];fresh,ev=make_ops(v)
 def evalsource(t,m,env):
  tag,i,*rest=t
  if tag=='v':return env[i]
  return ev(C[i][m[i]],tuple(evalsource(x,m,env) for x in rest))
 # Independently recompute allowed local tuples by evaluating free product/constructor normal forms.
 tables=[]
 for q in A:
  inds=sorted(deps(q['lhs'])|deps(q['rhs']));ctx={};varsort(q['lhs'],ctx);varsort(q['rhs'],ctx)
  env={i:fresh(s,i) for i,s in ctx.items()}
  allowed=set()
  for tup in itertools.product(*(range(len(C[i])) for i in inds)):
   m=dict(zip(inds,tup))
   if evalsource(q['lhs'],m,env)==evalsource(q['rhs'],m,env):allowed.add(tup)
  tables.append((inds,allowed))
 valid=[]
 # Complete enumeration, no CSP projection/forward pruning/memo.
 for full in itertools.product(*(range(len(c)) for c in C)):
  total_complete+=1
  if not any(ND[i][d] for i,d in enumerate(full)):continue
  if all(tuple(full[i] for i in inds) in allowed for inds,allowed in tables):valid.append(full)
 assert bool(valid)==bool(v['rootLabel']), v['id']
 for state in v['states']:
  label=int(any(all(m[i]==x for i,x in state['assignments']) for m in valid))
  assert state['label']==label,(v['id'],state)
  audited+=1
print('Independent exhaustive audit:',len(test),'problems,',audited,'partial states,',total_complete,'full assignments checked',flush=True)
for f in sorted(p.glob('constructor-*')):
 print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,flush=True)
