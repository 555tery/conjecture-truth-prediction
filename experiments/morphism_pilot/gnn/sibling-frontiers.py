import argparse,collections,functools,gzip,hashlib,itertools,json,sys
from pathlib import Path

FILES={'equational':'equational-graphs-metadata.json','category':'category-graphs-metadata.json','constructor':'constructor-graphs-metadata.json'}
ORDER='equational-order-boolean';WORD='equational-word-monoid';SEMIRING='equational-commutative-semiring';CATEGORY='equational-acyclic-category';PRODUCT='equational-free-constructor-products'
BROAD={ORDER:'order-boolean',SEMIRING:'commutative-monoid-semiring',WORD:'composition-product',CATEGORY:'composition-product',PRODUCT:'composition-product'}
POLICIES={'original':{ORDER:'train',WORD:'validation',SEMIRING:'test',CATEGORY:'reserved',PRODUCT:'reserved'},
 'augmented-original':{ORDER:'train',WORD:'validation',SEMIRING:'test',CATEGORY:'train',PRODUCT:'train'},
 'fresh-expanded-strict':{ORDER:'validation',WORD:'train',SEMIRING:'test',CATEGORY:'train',PRODUCT:'train'},
 'fresh-composition-heldout':{ORDER:'train',WORD:'test',SEMIRING:'validation',CATEGORY:'test',PRODUCT:'test'}}
def j(x):return json.dumps(x,separators=(',',':'),ensure_ascii=False)
def digest(x):return hashlib.sha256(j(x).encode()).hexdigest()
def immutable(x):return tuple(immutable(a) for a in x) if isinstance(x,list) else x
def deps(t):
 if t[0]!='a':return set()
 return {t[1]}.union(*(deps(x) for x in t[2:]))
def sort_vars(t,ctx):
 if t[0]=='v':assert ctx.setdefault(t[1],t[2])==t[2]
 elif t[0]=='a':
  for x in t[2:]:sort_vars(x,ctx)
def padd(a,b):
 d=dict(a)
 for m,c in b:d[m]=d.get(m,0)+c
 return tuple(sorted(d.items()))
def pmul(a,b):
 d={}
 for m,c in a:
  for n,e in b:
   q=tuple(sorted(m+n));d[q]=d.get(q,0)+c*e
 return tuple(sorted(d.items()))
def wordrev(a): return a[::-1].swapcase()
def equational_target(t):
 bits=(0xAAAA,0xCCCC,0xF0F0,0xFF00)
 b={'and':lambda a,b:a&b,'or':lambda a,b:a|b,'not':lambda a:(~a)&0xffff,'xor':lambda a,b:a^b,'zero':lambda:0,'one':lambda:0xffff}
 if t=='dist-lattice':return bits,[b['and'],b['or']]
 if t=='bounded-dist-lattice':return bits,[b[x] for x in ['and','or','zero','one']]
 if t=='boolean-algebra':return bits,[b[x] for x in ['and','or','not','zero','one']]
 if t=='boolean-ring':return bits,[b[x] for x in ['xor','and','zero','one']]
 if t=='semilattice':return (1,2,4,8),[b['or']]
 if t=='semilattice-unit':return (1,2,4,8),[b['or'],b['zero']]
 if t=='free-semigroup':return tuple('ABCD'),[lambda a,b:a+b]
 if t=='free-monoid':return tuple('ABCD'),[lambda a,b:a+b,lambda:'']
 if t=='reversal-monoid':return tuple('ABCD'),[lambda a,b:a+b,lambda:'',wordrev]
 if t=='commutative-monoid':return tuple('ABCD'),[lambda a,b:''.join(sorted(a+b)),lambda:'']
 fs=tuple((((i,),1),) for i in range(4))
 if t=='natural-semiring':return fs,[padd,pmul,lambda:(),lambda:(((),1),)]
 if t=='commutative-semiring-no-one':return fs,[padd,pmul,lambda:()]
 raise ValueError(t)
def build(p,source):
 if source=='equational':
  cands=[p['candidates']]*3;fresh,ops=equational_target(p['target'])
  def ev(t,env):
   return env[t[1]] if t[0]=='v' else ops[t[1]](*(ev(x,env) for x in t[2:]))
  def source_eval(t,m,env):
   return env[t[1]] if t[0]=='v' else ev(cands[t[1]][m[t[1]]],tuple(source_eval(x,m,env) for x in t[2:]))
  nd=[]
  for t in cands[0]:
   value=ev(t,fresh[:2]);nd.append(value!=ev(t,(fresh[2],fresh[1])) and value!=ev(t,(fresh[0],fresh[2])))
  nondeg=[nd]*3
  axioms=p['sourceAxioms']
  return cands,nondeg,axioms,source_eval,lambda l,r:fresh
 if source=='category':
  cands=p['candidates'];markers=p['markers']
  def source_eval(t,m,env):
   tag,i,*rest=t
   if tag=='v':return ((i,rest[0]),)
   if tag=='k':return tuple(markers[i]['path'])
   left,right=rest
   return tuple(y for x in cands[i][m[i]] for y in (source_eval(left,m,env) if x=='x' else source_eval(right,m,env) if x=='y' else (int(x[1:]),)))
  return cands,[[x==['x','y'] for x in cs] for cs in cands],[(q['lhs'],q['rhs']) for q in p['sourceAxioms']],source_eval,lambda l,r:None
 if source=='constructor':
  cands=p['candidates'];sorts=p['sorts'];ops=p['targetOps']
  def fresh(s,i,pos=''):
   t=sorts[s]
   if isinstance(t,str):return ('V',i,s,pos)
   return ('P',fresh(sorts.index(t[0]),i,pos+'0'),fresh(sorts.index(t[1]),i,pos+'1'))
  def ev(t,env):
   tag,i,*rest=t
   if tag=='v':return env[i]
   args=tuple(ev(x,env) for x in rest);kind=ops[i]['kind']
   if kind=='pair':return ('P',*args)
   if kind=='first':return args[0][1]
   if kind=='second':return args[0][2]
   return ('C',i,*args)
  def source_eval(t,m,env):
   tag,i,*rest=t
   return env[i] if tag=='v' else ev(cands[i][m[i]],tuple(source_eval(x,m,env) for x in rest))
  def env(l,r):
   ctx={};sort_vars(l,ctx);sort_vars(r,ctx)
   return {i:fresh(s,i) for i,s in ctx.items()}
  return cands,p['nondeg'],[(q['lhs'],q['rhs']) for q in p['sourceAxioms']],source_eval,env
 raise ValueError(source)
def projection_table(l,r,cands,evalsource,env):
 ids=sorted(deps(l)|deps(r));E=env(l,r);projs=[set() for _ in range(1<<len(ids))]
 allowed=0
 for tup in itertools.product(*(range(len(cands[i])) for i in ids)):
  m=dict(zip(ids,tup))
  if evalsource(l,m,E)!=evalsource(r,m,E):continue
  allowed+=1
  for mask in range(1<<len(ids)):
   projs[mask].add(tuple(tup[i] for i in range(len(ids)) if mask&(1<<i)))
 return ids,projs,allowed
def local_support(table,m):
 ids,projs,_=table;mask=0;tup=[]
 for j,i in enumerate(ids):
  if i in m:mask|=1<<j;tup.append(m[i])
 return tuple(tup) in projs[mask]
def filter_pass(m,tables,nondeg):
 return all(local_support(tab,m) for tab in tables) and any(nondeg[i][m[i]] if i in m else any(nondeg[i]) for i in range(len(nondeg)))
def counter():
 return collections.Counter()
def run(base,out):
 out.mkdir(parents=True,exist_ok=True)
 sstats=collections.defaultdict(counter);gstats=collections.defaultdict(counter)
 statesout=out/'state-local-filter.jsonl.gz';groupsout=out/'sibling-frontiers.jsonl.gz'
 # For equational targets, cached exact table by target and equation; generator uses fixed same signature/candidate list per target.
 eqcache={};allids=set();gidset=set();totalp=0
 with open(statesout,'wb') as sr,open(groupsout,'wb') as gr,gzip.GzipFile(filename='',fileobj=sr,mode='wb',mtime=0) as so,gzip.GzipFile(filename='',fileobj=gr,mode='wb',mtime=0) as go:
  for source,file in FILES.items():
   meta=json.loads((base/file).read_text());count=0
   for p in meta['problems']:
    totalp+=1;fam=p['family'];pid=p['id'];cands,nondeg,axioms,evalsource,env=build(p,source)
    nd={i:0 for i,c in enumerate(cands) if len(c)==1}
    if source=='constructor':assert nd==dict(p['forcedAssignments'])
    tables=[]
    for l,r in axioms:
     h=(p.get('target'),immutable(l),immutable(r))
     if source=='equational' and h in eqcache:tab=eqcache[h]
     else:
      tab=projection_table(l,r,cands,evalsource,env)
      if source=='equational':eqcache[h]=tab
     tables.append(tab)
    if source in ('category','constructor'):
     assert [tab[2] for tab in tables]==[q['allowed'] for q in p['localConstraintSizes']],pid
    observed={};stateindex={};groups=collections.defaultdict(list)
    for idx,st in enumerate(p['states']):
     rowid=pid+'-'+(f'{idx:03d}' if source=='equational' else str(idx));assert rowid not in allids;allids.add(rowid)
     m=dict(st['assignments']);assert all(m.get(i)==v for i,v in nd.items())
     assignment=tuple(sorted(m.items()));assert assignment not in observed
     ok=filter_pass(m,tables,nondeg);label=st['label']
     assert not label or ok,('unsound filter!',pid,assignment)
     info={'id':rowid,'presentation':pid,'family':fam,'label':label,'survivesLocalFilter':ok}
     so.write((j(info)+'\n').encode())
     observed[assignment]=(rowid,label,ok)
     c=sstats[fam];c['states']+=1;c['positive']+=label;c['negative']+=1-label;c['survivors']+=ok;c['positiveSurvivors']+=label*ok;c['negativeSurvivors']+=(1-label)*ok
     for i,d in assignment:
      if len(cands[i])<=1:continue
      parent=tuple((a,b) for a,b in assignment if a!=i);groups[(parent,i)].append((d,rowid,label,ok))
     count+=1
    for (parent,i),children in sorted(groups.items()):
     assert len({d for d,*_ in children})==len(children)
     pm=dict(parent)
     domains=[d for d in range(len(cands[i])) if filter_pass({**pm,i:d},tables,nondeg)]
     S=sorted(children);pos=sum(y==1 and ok for _,_,y,ok in S);neg=sum(y==0 and ok for _,_,y,ok in S)
     observedSurvivor=sum(ok for _,_,_,ok in S)
     assert set(d for d,_,_,ok in S if ok)<=set(domains)
     complete=len(S)==len(cands[i]);completeSurv=observedSurvivor==len(domains)
     # Parent may not be a sampled graph. Do not copy its label from any child as a negative.
     parentInfo=observed.get(parent)
     parentLabel=parentInfo[1] if parentInfo else p['rootLabel'] if pm==nd else None
     sid='FRONTIER-'+digest([pid,parent,i]);assert sid not in gidset;gidset.add(sid)
     rec={'id':sid,'presentation':pid,'family':fam,'broadGroup':BROAD[fam],
          'splits':{name:policy[fam] for name,policy in POLICIES.items()},
          'parentAssignments':parent,'parentObservedId':parentInfo[0] if parentInfo else None,'parentLabel':parentLabel,
          'nextSymbol':i,'domainSize':len(cands[i]),'soundSurvivorDomain':domains,
          'children':[{'id':rowid,'candidate':d,'label':y,'survivesLocalFilter':ok} for d,rowid,y,ok in S],
          'completeObserved':complete,'completeSurvivorObserved':completeSurv,
          'observedPositiveSurvivors':pos,'observedNegativeSurvivors':neg,'positiveNegativePairs':pos*neg}
     go.write((j(rec)+'\n').encode())
     c=gstats[fam];c['groups']+=1;c['children']+=len(S);c['completeObserved']+=complete;c['completeSurvivorObserved']+=completeSurv
     c['mixedObservedSurvivors']+=bool(pos and neg);c['mixedCompleteSurvivor']+=bool(pos and neg and completeSurv);c['positiveNegativePairs']+=pos*neg;c['pairsCompleteSurvivor']+=(pos*neg if completeSurv else 0)
     c['parentObserved']+=parentInfo is not None
   print(source,count,'states processed',flush=True)
 assert len(allids)==84825 and totalp==540
 def digest_file(path):return hashlib.sha256(path.read_bytes()).hexdigest()
 def totals(counters,fs):return dict(sum((counters[f] for f in fs),collections.Counter()))
 report={'version':'sibling-frontier-v1','scope':'All 84,825 frozen source rows. Exact local table support for each individual axiom plus nondegeneracy feasibility. A sound filter, not global joint satisfiability.',
         'states':{'file':statesout.name,'sha256':digest_file(statesout),'total':len(allids),'families':{f:dict(c) for f,c in sstats.items()}},
         'frontiers':{'file':groupsout.name,'sha256':digest_file(groupsout),'total':len(gidset),'families':{f:dict(c) for f,c in gstats.items()}},
         'policies':{name:{split:{'states':totals(sstats,[f for f in policy if policy[f]==split]),'frontiers':totals(gstats,[f for f in policy if policy[f]==split])} for split in ('train','validation','test','reserved')} for name,policy in POLICIES.items()},
         'notes':['Child records exist in original sampled corpus. Unobserved candidate sound-survivor status is exact, but global labels absent; never infer negatives from missing rows.','A child can belong to several parents; group/presentation correlated. Use mixed survivor siblings only; weight per frontier/presentation, not raw pair counts.','For strict complete-survivor listwise evaluation require completeSurvivorObserved=true; sampled incomplete groups can train pairwise but label coverage is not exhaustive.','The filter rejects only mathematically excluded local assignments and impossible nontriviality. Positive states all passed (asserted).','No coupled/Burnside evaluation data accessed.']}
 (out/'FRONTIER_MANIFEST.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report['states']['families'],indent=2));print(json.dumps(report['frontiers']['families'],indent=2),flush=True)
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('base',type=Path);a.add_argument('output',type=Path);args=a.parse_args();run(args.base,args.output)
