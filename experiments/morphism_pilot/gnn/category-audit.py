import gzip,json,itertools,collections,random,hashlib
from pathlib import Path
import sys
p=Path(sys.argv[1] if len(sys.argv)>1 else '.')
M=json.loads((p/'category-graphs-metadata.json').read_text())
problems={v['id']:v for v in M['problems']}
assert len(problems)==M['counts']['problems']
counts=collections.Counter(); ids=set()
for v in problems.values():
 arrows=v['primitiveArrows']
 assert all(i<j for i,j in arrows)
 for t,C in zip(v['sourceOps'],v['candidates']):
  i,j,l=t['vertices']; assert C[0]==['x','y']
  for c in C:
   u=i
   for token in c:
    edge=[i,j] if token=='x' else [j,l] if token=='y' else arrows[int(token[1:])]
    assert edge[0]==u;u=edge[1]
   assert u==l
   assert (('x' in c and 'y' in c) == (c==['x','y']))
with gzip.open(p/'category-graphs.jsonl.gz','rt') as f:
 for line in f:
  d=json.loads(line);q,k=d['id'].rsplit('-',1);assert d['id'] not in ids;ids.add(d['id'])
  assert d['family']=='equational-acyclic-category' and d['split']=='train' and d['label']==problems[q]['states'][int(k)]['label']
  assert all(len(v)==32 and set(v)<={0,1} and sum(v[16:19])==1 and sum(v[20:25])==1 for v in d['nodes'])
  N=len(d['nodes']);assert all(0<=a<N and 0<=b<N and 0<=r<16 for a,b,r in d['edges'])
  counts[d['label']]+=1
print('Structural validation:',len(problems),len(ids),dict(counts),flush=True)
rng=random.Random(144133)
small=[v for v in problems.values() if len(v['sourceOps'])==4]
large=[v for v in problems.values() if len(v['sourceOps'])>4]
test=small+rng.sample(large,min(10,len(large)))
audited=0;total_complete=0
for v in test:
 C=v['candidates'];A=v['sourceAxioms'];marks=v['markers']
 def ev(t,m):
  tag,i,*rest=t
  if tag=='v':return ((int(i),int(rest[0])),)
  if tag=='k':return tuple(marks[i]['path'])
  left,right=rest
  return tuple(y for x in C[i][m[i]] for y in (ev(left,m) if x=='x' else ev(right,m) if x=='y' else (int(x[1:]),)))
 # Independent complete enumeration; no CSP projections, no memoization.
 valid=[]
 for full in itertools.product(*(range(len(c)) for c in C)):
  total_complete+=1
  if 0 not in full:continue
  if all(ev(q['lhs'],full)==ev(q['rhs'],full) for q in A):valid.append(full)
 assert bool(valid)==bool(v['rootLabel']), v['id']
 for state in v['states']:
  label=int(any(all(m[i]==x for i,x in state['assignments']) for m in valid))
  assert state['label']==label,(v['id'],state)
  audited+=1
print('Independent exhaustive audit:',len(test),'problems,',audited,'states,',total_complete,'full assignments checked',flush=True)
for f in sorted(p.glob('category-*')):
 print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,flush=True)
