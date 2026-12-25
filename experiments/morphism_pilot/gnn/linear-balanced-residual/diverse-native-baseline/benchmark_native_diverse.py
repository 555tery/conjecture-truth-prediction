"""Train/validation only parity, static and recursive native exact baseline comparison.
Test folder is rejected in this prelock program.
"""
import argparse,collections,gzip,hashlib,itertools,json,random,statistics,time
from pathlib import Path
import numpy as np
from native_exact_solver import NativeExact,exact_search
from evaluate_post_gac_residual import solve
from compiled_post_gac import CompiledFeatures
from compiled_pair_factor import CompiledPair
class PairRanker(CompiledPair):
 def scalar(self,d):return self.pair(d)[0]

def audit(cohort):
 manifest=json.loads((cohort/'LINEAR_LABEL_MANIFEST.json').read_text());specs={p['id']:p for p in manifest['presentations']};assert all(p['split']in ('train','validation')for p in specs.values())
 tab={k:[(tuple(t['scope']),tuple(map(tuple,t['allowedRows'])))for t in s['tables']]for k,s in specs.items()};backend={k:NativeExact(v)for k,v in tab.items()};pri={r['id']:r['priority']for r in read(cohort/'linear-symbolic.jsonl.gz')};pair={r['id']:r['priority']for r in read(cohort/'linear-pair-symbolic.jsonl.gz')};groups=list(read(cohort/'linear-frontiers.jsonl.gz'));stat=collections.Counter();err=perr=0.
 # Audit actual emitted GAC transitions, including omitted rejected candidates, same exact parent and full domains.
 for f in groups:
  pid=f['presentation'];b=backend[pid];d=f['parentDomains'];i=f['nextSymbol']
  if d is None:continue
  q,p=b.propagate(d);assert tuple(d)==q
  if i is None:continue
  cs={c['candidate']:c for c in f['children']};assert set(cs)==set(f['soundSurvivorDomain'])
  for v in range(d[i].bit_length()):
   if d[i]>>v&1:
    x=list(d);x[i]=1<<v;q,npb=b.propagate(x);stat['candidateGacChecks']+=1
    assert (q is None)==(v not in cs)
    if q is None:continue
    c=cs[v];assert tuple(c['propagatedDomains'])==q;s=b.scalar(q);p=b.pair(q)[0];err=max(err,abs(s-pri[c['id']]));perr=max(perr,abs(p-pair[c['id']]));assert err<1e-10 and perr<1e-10
    stat['survivors']+=1;stat['positive']+=c['h'];stat['negative']+=1-c['h']
  stat['groups']+=1
 # Work and exact table-probe parity vs Python reference under the identical traversal and score tie rule.
 parity={};modes=('grammar','scalar','pair')
 for mode in modes:
  ref=[];new=[]
  for p0 in specs.values():
   old=solve(p0,mode='grammar'if mode=='grammar'else 'symbolic',compiled=None if mode=='grammar'else CompiledFeatures if mode=='scalar'else PairRanker,stable=True);now=exact_search(p0,mode)
   assert old['h']==now['h'];assert old['work']==now['work'],(p0['id'],mode,old['work'],now['work']);assert old['counts']['tableProbes']==now['counts']['tableProbes']
   ref.append(old);new.append(now)
  parity[mode]=dict(roots=len(new),work=sum(x['work']for x in new),tableProbes=sum(x['counts']['tableProbes']for x in new),pythonWall=sum(x['seconds']['wallIncludingSetup']for x in ref),nativeWall=sum(x['seconds']['wallIncludingSetup']for x in new))
 return list(specs.values()),groups,dict(counts=dict(stat),maxPriorityError=err,maxPairError=perr,recursiveParity=parity,manifestSha256=hashlib.sha256((cohort/'LINEAR_LABEL_MANIFEST.json').read_bytes()).hexdigest())

def read(p):
 with gzip.open(p,'rt')as f:
  for line in f:yield json.loads(line)

def main():
 p=argparse.ArgumentParser();p.add_argument('suite',type=Path);p.add_argument('out',type=Path);p.add_argument('--repeats',type=int,default=3);a=p.parse_args();cohorts=[p for p in sorted(a.suite.iterdir())if p.name.startswith(('train-','validation-'))and (p/'LINEAR_LABEL_MANIFEST.json').exists()];assert cohorts
 modes=['grammar','scalar','exact-scalar','pair','probe-pair'];allout={};rng=random.Random(82615)
 for cohort in cohorts:
  specs,groups,proof=audit(cohort);runs={k:[]for k in modes}
  for j in range(a.repeats):
   order=modes[:];rng.shuffle(order)
   for k in order:
    rr=[exact_search(s,k)for s in specs];stat=collections.Counter();timing=collections.Counter()
    for r in rr:stat.update(r['counts']);timing.update(r['seconds'])
    z=dict(work=sum(r['work']for r in rr),counts=dict(stat),seconds=dict(timing),unusedPrefetch=sum(r['unusedPrefetch']for r in rr),perPresentation={r['id']:r['work']for r in rr},h={r['id']:r['h']for r in rr})
    if runs[k]:assert z['perPresentation']==runs[k][0]['perPresentation']
    runs[k].append(z);print(cohort.name,k,j,z['work'],round(z['seconds']['wallIncludingSetup'],4),stat['lookaheadGacCalls'],flush=True)
  truth=runs['grammar'][0]['h'];assert all(r['h']==truth for v in runs.values()for r in v)
  summary={k:dict(work=v[0]['work'],counts=v[0]['counts'],unusedPrefetch=v[0]['unusedPrefetch'],median={q:statistics.median(r['seconds'].get(q,0.)for r in v)for q in ('wallIncludingSetup','wall','setup','filter','rankingInclusive','rankingExclusive','lookaheadFilter')},runs=v)for k,v in runs.items()}
  allout[cohort.name]=dict(proof=proof,roots=len(specs),verifiedPositives=sum(truth.values()),methods=summary)
  a.out.write_text(json.dumps(dict(scope='train/validation only; strong native exact baseline and bounded one-ply lookahead, no labels in ranking; all probes charged, cached immediate children consumed; depth<=2, cap4 fixed; no pruning beyond same GAC',cohorts=allout),indent=2)+'\n')
 print('completed',len(allout),'cohorts')
if __name__=='__main__':main()
