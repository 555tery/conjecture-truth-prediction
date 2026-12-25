"""Complete-frontier exact marginal work, same GAC survivors. Speculative extra work charged."""
import argparse,collections,gzip,json,math,statistics,time,itertools
from pathlib import Path
from native_exact_solver import NativeExact,next_var,bits

def read(p):
 with gzip.open(p,'rt')as f:
  for line in f:yield json.loads(line)

def main():
 p=argparse.ArgumentParser();p.add_argument('suite',type=Path);p.add_argument('out',type=Path);a=p.parse_args();allout={};modes=('grammar','scalar','exact-scalar','pair','probe-pair')
 for cohort in sorted(a.suite.iterdir()):
  if not cohort.name.startswith(('train-','validation-'))or not (cohort/'LINEAR_LABEL_MANIFEST.json').exists():continue
  specs={s['id']:s for s in json.loads((cohort/'LINEAR_LABEL_MANIFEST.json').read_text())['presentations']};assert all(s['split']in ('train','validation')for s in specs.values());b={k:NativeExact([(tuple(t['scope']),t['allowedRows'])for t in s['tables']])for k,s in specs.items()};stat={k:collections.Counter()for k in modes};timing={k:[]for k in modes};rows={k:[]for k in modes}
  for g in read(cohort/'linear-frontiers.jsonl.gz'):
   assert g['split']in ('train','validation')and g['completeSurvivorObserved'];cs=g['children'];assert set(c['candidate']for c in cs)==set(g['soundSurvivorDomain']);b0=b[g['presentation']];depth=len(g['parentAssignments']);oracle=min((c['c']for c in cs if c['h']),default=sum(c['c']for c in cs))
   for mode in modes:
    t=time.perf_counter();scores=[];probe={};nprobes=0;nchecks=0
    for c in cs:
     d=tuple(c['propagatedDomains']);idx=c['candidate']
     if mode=='grammar' or len(cs)<2:v=(0,)
     elif mode=='scalar':v=(round(b0.scalar(d),12),)
     elif mode=='exact-scalar':v=(b0.exact_priority(d)[0],)
     elif mode=='pair':v=(round(b0.pair(d)[0],12),)
     else:
      i=next_var(d)
      if i is None:v=(2,0.,0.,0.)
      else:
       current=b0.pair(d)[0]
       if depth>2 or d[i].bit_count()>4:v=(1,current,0.,current)
       else:
        children=[];calls=0
        for x in bits(d[i]):
         q,n=b0.propagate(d[:i]+(1<<x,)+d[i+1:]);calls+=1;nprobes+=n
         if q is not None:children.append(q)
        nchecks+=calls;probe[idx]=calls
        v=(1,max(b0.pair(q)[0]for q in children),len(children)/d[i].bit_count(),current)if children else (0,-1e9,0.,current)
     scores.append(v)
    order=sorted(range(len(cs)),key=lambda i:(tuple(-v for v in scores[i]),cs[i]['candidate']));timing[mode].append(time.perf_counter()-t)
    work=0;visited=[]
    for i in order:
     c=cs[i];work+=c['c'];visited.append(c['candidate'])
     if c['h']:break
    unused=sum(v for k,v in probe.items()if k not in visited);actual=work+unused
    # Cached immediate children consumed on every visited candidate, so only unvisited probe calls
    # add to archived deterministic marginal work. These are actual extra filter invocations.
    s=stat[mode];s.update(groups=1,work=actual,archiveWork=work,extraUnusedProbeCalls=unused,probeGacCalls=nchecks,probeTableProbes=nprobes,oracle=oracle)
    for i,j in itertools.combinations(range(len(cs)),2):
     x,y=cs[i],cs[j];delta=y['h']*x['c']-x['h']*y['c']
     if delta:s['regretPairs']+=1;s['concordant']+=int((scores[j]>scores[i])==(delta>0))if scores[i]!=scores[j]else 0;s['ties']+=scores[i]==scores[j]
    rows[mode].append(dict(id=g['id'],work=actual,archiveWork=work,extraUnusedProbeCalls=unused))
  allout[cohort.name]={k:dict(stat[k],scoreWall=sum(timing[k]),scoreMedian=statistics.median(timing[k]),perFrontier=rows[k])for k in modes}
  print(cohort.name,{k:(v['work'],v['archiveWork'],v['extraUnusedProbeCalls'])for k,v in allout[cohort.name].items()},flush=True)
 a.out.write_text(json.dumps(dict(scope='same complete GAC survivors; marginal archived child work with charged speculative unvisited probe filter calls; no global labels in ranking; depth<=2, cap4 fixed; lookahead cache reuse within each visited child; recursive runtime independently benchmarked',cohorts=allout),indent=2)+'\n')
if __name__=='__main__':main()
