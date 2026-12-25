"""Frozen exact-rational tie-only, full model, scalar and grammar comparisons. No tuning."""
import argparse,json,random,statistics,hashlib
from pathlib import Path
from evaluate_post_gac_residual import solve,load_model
from compiled_post_gac import CompiledFeatures

def main():
 p=argparse.ArgumentParser();p.add_argument('suite',type=Path);p.add_argument('manifest',type=Path);p.add_argument('out',type=Path);p.add_argument('--split',choices=['validation','test'],default='test');p.add_argument('--repeats',type=int,default=5);a=p.parse_args()
 specs=[x for x in json.loads(a.manifest.read_text())['presentations']if x['split']==a.split]
 models={f.stem:load_model(f)for f in sorted((a.suite/'models').glob('*.npz'))};order=['grammar','symbolic','exact-symbolic',*models,*('tie-'+k for k in models)]
 output={k:[]for k in order};rng=random.Random(82615)
 for i in range(a.repeats):
  rng.shuffle(order)
  for k in order:
   name=k.removeprefix('tie-');name='symbolic'if name=='exact-symbolic'else name
   rows=[solve(s,models.get(name),name if name in ('grammar','symbolic')else 'learned',compiled=CompiledFeatures if k!='grammar'else None,stable=True,tieOnly=k.startswith('tie-')or k=='exact-symbolic',maxRankDepth=2)for s in specs]
   d=dict(work=sum(x['work']for x in rows),wall=sum(x['seconds']['wallIncludingSetup']for x in rows),searchWall=sum(x['seconds']['wall']for x in rows),setup=sum(x['seconds']['setup']for x in rows),ranking=sum(x['seconds'].get('ranking',0.)for x in rows),filter=sum(x['seconds'].get('filter',0.)for x in rows),rankedStates=sum(x['counts'].get('rankedStates',0)for x in rows),primaryTiedStates=sum(x['counts'].get('primaryTiedStates',0)for x in rows),tieEligibleStates=sum(x['counts'].get('tieEligibleStates',0)for x in rows),rows=rows if i==0 else None)
   output[k].append(d);print(k,i,{j:v for j,v in d.items()if j!='rows'},flush=True)
 result={k:dict(work=v[0]['work'],rankedStates=v[0]['rankedStates'],primaryTiedStates=v[0]['primaryTiedStates'],tieEligibleStates=v[0]['tieEligibleStates'],median={q:statistics.median(r[q]for r in v)for q in ('wall','searchWall','setup','ranking','filter')},runs=v)for k,v in output.items()}
 base={x['id']:x['h']for x in result['grammar']['runs'][0]['rows']}
 for k,v in result.items():
  assert all(r['work']==v['work']for r in v['runs']);assert {x['id']:x['h']for x in v['runs'][0]['rows']}==base
 out=dict(split=a.split,scope='same frozen models, same GAC/variable order/verifier; exact tie mode strictly orders rational local support product first, learned scores only inside exact ties at parent depths0-2; zero extra inference at singleton classes; full group centering before selective scoring',backendSha256=hashlib.sha256(Path(__file__).with_name('post_gac_features.cpp').read_bytes()).hexdigest(),models={k:hashlib.sha256((a.suite/'models'/(k+'.npz')).read_bytes()).hexdigest()for k in models},results=result)
 a.out.write_text(json.dumps(out,indent=2)+'\n')
 for k,v in result.items():print(k,v['work'],v['tieEligibleStates'],v['median'])
if __name__=='__main__':main()
