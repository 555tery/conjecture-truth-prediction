import argparse,collections,functools,gzip,hashlib,importlib.util,itertools,json,math,sys
from pathlib import Path
from dataclasses import dataclass

spec=importlib.util.spec_from_file_location('sibling_frontiers',Path(__file__).with_name('sibling-frontiers.py'))
sf=importlib.util.module_from_spec(spec);spec.loader.exec_module(sf)

@dataclass(frozen=True)
class Work:
 h:int
 expansions:int
 filterCalls:int
 localProbes:int
 nondegChecks:int
 terminalVisits:int
 @property
 def c(self):return self.expansions+self.filterCalls

def digest_file(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def write(gz,x):gz.write((json.dumps(x,separators=(',',':'),ensure_ascii=False)+'\n').encode())
def open_gzip(path,stack):
 raw=stack.enter_context(open(path,'wb'))
 return stack.enter_context(gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0))
def filter_and_dfs(cands,nondeg,tables):
 n=len(cands);domains=[len(cs) for cs in cands]
 @functools.cache
 def filt(state):
  m={i:x for i,x in enumerate(state) if x>=0};probes=0
  for tab in tables:
   probes+=1
   if not sf.local_support(tab,m):return False,probes,0
  nd=any(nondeg[i][x] if x>=0 else any(nondeg[i]) for i,x in enumerate(state))
  return nd,probes,1

 @functools.cache
 def dfs(state):
  # Entry is an already-filtered survivor; current prefilter is sunk.
  assert filt(state)[0]
  i=next((i for i,x in enumerate(state) if x<0),None)
  if i is None:return Work(1,1,0,0,0,1)
  children=[];probes=0;ndchecks=0
  # Eager shared filter, not ranking/learning; grammar order frozen.
  for d in range(domains[i]):
   u=state[:i]+(d,)+state[i+1:];ok,p,q=filt(u);probes+=p;ndchecks+=q
   if ok:children.append(u)
  exp=1;calls=domains[i];terminal=0
  for q in children:
   sub=dfs(q)
   exp+=sub.expansions;calls+=sub.filterCalls;probes+=sub.localProbes;ndchecks+=sub.nondegChecks;terminal+=sub.terminalVisits
   if sub.h:return Work(1,exp,calls,probes,ndchecks,terminal)
  return Work(0,exp,calls,probes,ndchecks,terminal)

 def evaluate(state):
  ok,p,q=filt(state)
  if not ok:return False,p,q,Work(0,0,0,0,0,0)
  return True,p,q,dfs(state)

 # Independent literal recursion (no cached DFS). Count every eager child filter and visitation.
 def literal(state):
  ok,_,_=filt(state)
  if not ok:return 0,0,0,0,0,0
  i=next((i for i,x in enumerate(state) if x==-1),None)
  if i is None:return 1,1,0,0,0,1
  queue=[];exp=1;calls=0;probes=0;nd=0;term=0
  for value in range(domains[i]):
   child=list(state);child[i]=value;child=tuple(child)
   passed,p,d=filt(child);calls+=1;probes+=p;nd+=d
   if passed:queue.append(child)
  for child in queue:
   h,e,c,p,d,t=literal(child)
   exp+=e;calls+=c;probes+=p;nd+=d;term+=t
   if h:return 1,exp,calls,probes,nd,term
  return 0,exp,calls,probes,nd,term
 return evaluate,literal,dfs,filt

def distribution(values):
 if not values:return {'count':0}
 x=sorted(values)
 def quantile(q):return x[int(q*(len(x)-1))]
 return {'count':len(x),'min':x[0],'p25':quantile(.25),'median':quantile(.5),'p75':quantile(.75),'p90':quantile(.9),'p99':quantile(.99),'max':x[-1],'sum':sum(x)}

def main(base,out):
 from contextlib import ExitStack
 out.mkdir(parents=True,exist_ok=True)
 known={}
 with gzip.open(out/'state-local-filter.jsonl.gz','rt') as f:
  for line in f:
   d=json.loads(line);known[d['id']]=(d['label'],d['survivesLocalFilter'])
 statepath=out/'state-baseline-costs.jsonl.gz'
 stats=collections.defaultdict(collections.Counter);costs={};costvalues=collections.defaultdict(lambda:collections.defaultdict(list))
 eqcache={};audited=0;presentations=0
 with ExitStack() as stack:
  gz=open_gzip(statepath,stack)
  for source,file in sf.FILES.items():
   meta=json.loads((base/file).read_text());count=0
   for p in meta['problems']:
    fam=p['family'];pid=p['id'];presentations+=1
    cands,nondeg,axioms,ev,env=sf.build(p,source)
    nd={i:0 for i,c in enumerate(cands) if len(c)==1}
    if source=='constructor':assert nd==dict(p['forcedAssignments'])
    tables=[]
    for l,r in axioms:
     h=(p.get('target'),sf.immutable(l),sf.immutable(r))
     if source=='equational' and h in eqcache:tab=eqcache[h]
     else:
      tab=sf.projection_table(l,r,cands,ev,env)
      if source=='equational':eqcache[h]=tab
     tables.append(tab)
    evaluate,literal,dfs,filt=filter_and_dfs(cands,nondeg,tables)
    root=tuple(nd.get(i,-1) for i in range(len(cands)))
    assert evaluate(root)[3].h==p['rootLabel'],('root disagreement',pid)
    audit_h=set()
    for idx,st in enumerate(p['states']):
     rowid=pid+'-'+(f'{idx:03d}' if source=='equational' else str(idx))
     m=dict(st['assignments']);state=tuple(m.get(i,-1) for i in range(len(cands)))
     ok,preprobes,prend,result=evaluate(state)
     expected=known.pop(rowid)
     assert (result.h,ok)==expected and result.h==st['label'],('state disagreement',rowid)
     if ok and result.h not in audit_h and result.c<=20000:
      assert literal(state)==(result.h,result.expansions,result.filterCalls,result.localProbes,result.nondegChecks,result.terminalVisits),('literal DFS discrepancy',rowid)
      audit_h.add(result.h);audited+=1
     rec={'id':rowid,'presentation':pid,'family':fam,'splits':{name:policy[fam] for name,policy in sf.POLICIES.items()},
          'h':result.h,'survivesLocalFilter':ok,'c':result.c,
          'firstWitnessCost':result.c if result.h else None,'failedExhaustCost':result.c if not result.h else None,
          'survivorExpansions':result.expansions,'childFilterCalls':result.filterCalls,
          'childLocalTableProbes':result.localProbes,'childNondegChecks':result.nondegChecks,'terminalVisits':result.terminalVisits,
          'initialFilterLocalTableProbes':preprobes,'initialFilterNondegChecks':prend}
     costs[rowid]=(result.h,result.c,ok,fam)
     write(gz,rec);z=stats[fam];z['states']+=1;z['survivors']+=ok;z['hits']+=result.h;z['failedSurvivors']+=int(ok and not result.h)
     if ok:costvalues[fam]['firstWitness' if result.h else 'failedExhaust'].append(result.c)
     count+=1
    stats[fam]['presentations']+=1;stats[fam]['memoizedDFSStates']+=dfs.cache_info().currsize;stats[fam]['memoizedFilterStates']+=filt.cache_info().currsize
    dfs.cache_clear();filt.cache_clear()
   print('costs',source,count,flush=True)
 assert not known and len(costs)==84825 and presentations==540
 print('literal DFS audits',audited,flush=True)
 groupspath=out/'frontier-baseline-costs.jsonl.gz';pairs={name:out/('regret-train-'+name+'.jsonl.gz') for name in sf.POLICIES}
 groupstats=collections.defaultdict(collections.Counter);policystats={name:collections.defaultdict(collections.Counter) for name in sf.POLICIES}
 groups=0;seen_group_ids=set()
 with ExitStack() as stack:
  gz=open_gzip(groupspath,stack);pairgz={name:open_gzip(path,stack) for name,path in pairs.items()}
  with gzip.open(out/'sibling-frontiers.jsonl.gz','rt') as f:
   for line in f:
    q=json.loads(line);gid=q['id'];assert gid not in seen_group_ids;seen_group_ids.add(gid);fam=q['family'];groups+=1
    children=[]
    for child in q['children']:
     rowid=child['id'];h,c,ok,ff=costs[rowid]
     assert (h,ok,ff)==(child['label'],child['survivesLocalFilter'],fam)
     if ok:children.append({'id':rowid,'candidate':child['candidate'],'h':h,'c':c})
    children.sort(key=lambda t:t['candidate'])
    assert len(children)==q['observedPositiveSurvivors']+q['observedNegativeSurvivors']
    complete=q['completeSurvivorObserved'];assert complete==(len(children)==len(q['soundSurvivorDomain']))
    hit=sum(t['h'] for t in children);fail=len(children)-hit
    counts=collections.Counter()
    counts['groups']=1;counts['observedSurvivorChildren']=len(children);counts['soundSurvivorDomain']=len(q['soundSurvivorDomain']);counts['completeSurvivorGroups']=int(complete)
    counts['multiSurvivorGroups']=int(len(children)>=2);counts['completeMultiSurvivorGroups']=int(complete and len(children)>=2)
    counts['mixedGroups']=int(bool(hit and fail));counts['mixedCompleteGroups']=int(bool(hit and fail and complete))
    allpairs=[]
    for left,right in itertools.combinations(children,2):
     hi,ci=left['h'],left['c'];hj,cj=right['h'],right['c'];delta=hj*ci-hi*cj
     counts['observedPairs']+=1
     if hi!=hj:counts['mixedPairs']+=1
     elif hi:counts['bothHitPairs']+=1
     else:counts['bothFailPairs']+=1
     if not delta:counts['ties']+=1;continue
     counts['nonzeroRegretPairs']+=1;counts['absoluteRegretSum']+=abs(delta)
     if hi==hj==1:counts['unequalHitCostPairs']+=1
     if complete:counts['completeNonzeroRegretPairs']+=1
     rec={'frontierId':gid,'presentation':q['presentation'],'family':fam,'broadGroup':q['broadGroup'],
          'leftId':left['id'],'rightId':right['id'],'leftCandidate':left['candidate'],'rightCandidate':right['candidate'],
          'leftH':hi,'rightH':hj,'leftC':ci,'rightC':cj,'delta':delta,
          'preferred':'right' if delta>0 else 'left','weight':abs(delta),'completeSurvivorObserved':complete}
     # Training-only pair data. Held-out cost sidecar is evaluation-only, no regret target rows emitted.
     for name,split in q['splits'].items():
      assert split==sf.POLICIES[name][fam]
      if split=='train':write(pairgz[name],rec)
    counts['informativeGroups']=int(bool(counts['nonzeroRegretPairs']))
    counts['completeInformativeGroups']=int(bool(complete and counts['nonzeroRegretPairs']))
    groupstats[fam].update(counts)
    for name,split in q['splits'].items():policystats[name][split].update(counts)
    write(gz,{'id':gid,'presentation':q['presentation'],'family':fam,'splits':q['splits'],
              'children':children,'soundSurvivorDomainSize':len(q['soundSurvivorDomain']),
              'completeSurvivorObserved':complete,'coverage':'full-surviving-domain' if complete else 'sampled-observed-survivors',
              'counts':dict(counts)})
 assert groups==115242
 report={'version':'baseline-cost-regret-v1','baseline':'Eager sound local filter of every candidate in next least-index unresolved symbol, then recursively visit surviving candidates in frozen candidate-index order until first witness or exhaustion. Entry child prefilter is sunk. No optimization, no learned ranking.',
         'cost':'c = survivor node expansions (including terminal) + local filter calls on child candidates generated below entry. Exact integer work count, not measured wall-clock; separately records exact membership-probe/nondegeneracy counts. Filter-rejected entry has c=0 marginal cost; no regret pair generated.',
         'regret':'delta=h_j*c_i-h_i*c_j, positive means prefer j. Relative cost of order i,j vs j,i for deterministic stop-on-first-success when sibling branch costs are independent/additive; c_i is fixed baseline traversal inside branch. Not globally optimal proof search or learned probability. Training pair exports only nonzero deltas on that policy\'s train split; costs on val/test evaluation diagnostic only.',
         'coverage':'All observed state costs exact and independently h-checked. Full oracle complete means all sound-filter surviving domain values appear as observed graphs; sampled means missing surviving candidates have no cost label here. Repeated states/parents/presentations correlated.',
         'states':{'file':statepath.name,'sha256':digest_file(statepath),'total':len(costs),'presentations':presentations,'literalDFSChecks':audited,
                   'families':{f:{**dict(z),'costDistribution':{k:distribution(v) for k,v in costvalues[f].items()}} for f,z in stats.items()}},
         'frontiers':{'file':groupspath.name,'sha256':digest_file(groupspath),'total':groups,'families':{f:dict(z) for f,z in groupstats.items()}},
         'policyPairs':{name:{'file':pairs[name].name,'sha256':digest_file(pairs[name]),'trainingPairs':policystats[name]['train']['nonzeroRegretPairs'],
                              'splits':{split:dict(z) for split,z in ss.items()}} for name,ss in policystats.items()}}
 (out/'COST_REGRET_MANIFEST.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report['states']['families'],indent=2));print(json.dumps(report['frontiers']['families'],indent=2))
 print('training pair counts',{name:q['trainingPairs'] for name,q in report['policyPairs'].items()},flush=True)

if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('base',type=Path);a.add_argument('output',type=Path);v=a.parse_args();main(v.base,v.output)
