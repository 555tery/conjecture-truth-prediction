"""CPU backend parity and profiling on train/validation only (no labels loaded)."""
import argparse,gzip,json,time,random,statistics
from pathlib import Path
import numpy as np
from post_gac_residual import post_gac_features
from compiled_post_gac import CompiledFeatures

def main():
 p=argparse.ArgumentParser();p.add_argument('suite',type=Path);p.add_argument('out',type=Path);p.add_argument('--repeats',type=int,default=5);a=p.parse_args()
 manifest=json.loads((a.suite/'RESIDUAL_MANIFEST.json').read_text());specs={v['id']:v for v in manifest['presentations']if v['split']in ('train','validation')}
 tabs={k:[(tuple(t['scope']),np.asarray(t['allowedRows'],np.int64))for t in s['tables']]for k,s in specs.items()};st=time.perf_counter();compiled={k:CompiledFeatures(t)for k,t in tabs.items()};prep=time.perf_counter()-st
 cases=[]
 with gzip.open(a.suite/'residual-frontiers.jsonl.gz','rt')as f:
  for ln in f:
   g=json.loads(ln)
   if g['split']not in ('train','validation'):continue
   for c in g['children']:cases.append((g['presentation'],c['propagatedDomains'],g['parentDomains'],[i for i,*_ in c['assignments']]))
 ref=[];err=0.;scoreerr=0.
 for pid,d,p,ass in cases:
  x,s=post_gac_features(d,tabs[pid],p,ass);y,z=compiled[pid](d,p,ass);err=max(err,float(np.max(np.abs(x-y))));scoreerr=max(scoreerr,abs(s-z));ref.append(x)
  np.testing.assert_allclose(x,y,atol=1e-11,rtol=1e-12);assert abs(s-z)<1e-11
 times={k:[]for k in ('python','compiled')};rng=random.Random(82615)
 for i in range(a.repeats):
  order=list(times);rng.shuffle(order)
  for k in order:
   t=time.perf_counter()
   for pid,d,p,ass in cases:
    if k=='python':post_gac_features(d,tabs[pid],p,ass)
    else:compiled[pid](d,p,ass)
   times[k].append(time.perf_counter()-t)
 out=dict(rows=len(cases),preparationSeconds=prep,maxFeatureAbsDifference=err,maxScoreDifference=scoreerr,tolerance=dict(atol=1e-11,rtol=1e-12),times=times,medianSpeedup=statistics.median(times['python'])/statistics.median(times['compiled']))
 print(json.dumps(out,indent=2));a.out.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
