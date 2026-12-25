"""Frozen backend-only A/B. Equal native scalar baseline; exact independent verifier remains as before."""
import argparse,json,random,statistics,time,hashlib
from pathlib import Path
from evaluate_post_gac_residual import solve,load_model
from compiled_post_gac import CompiledFeatures

def main():
 p=argparse.ArgumentParser();p.add_argument('suite',type=Path);p.add_argument('out',type=Path);p.add_argument('--repeats',type=int,default=5);p.add_argument('--split',choices=['validation','test'],default='test');p.add_argument('--stable',action='store_true');p.add_argument('--compare-python',action='store_true');a=p.parse_args()
 specs=[x for x in json.loads((a.suite/'RESIDUAL_MANIFEST.json').read_text())['presentations']if x['split']==a.split]
 models={f.stem:load_model(f)for f in sorted((a.suite/'models').glob('*.npz'))};order=['grammar','symbolic',*models];old=None
 if a.compare_python:order += ['python-'+k for k in ('symbolic',*models)]
 if a.split=='test':old=json.loads((a.suite/'frozen-test-results.json').read_text())['recursive']
 output={k:[]for k in order};rng=random.Random(82615)
 for i in range(a.repeats):
  rng.shuffle(order)
  for k in order:
   name=k.removeprefix('python-');rows=[solve(s,models.get(name),name if name in ('grammar','symbolic')else 'learned',compiled=CompiledFeatures if k!='grammar' and not k.startswith('python-') else None,stable=a.stable)for s in specs]
   if old:
    ref={v['id']:v for v in old[name]['perPresentation']};assert all(x['h']==ref[x['id']]['h'] for x in rows)
    parity=sum(x['work']!=ref[x['id']]['work']for x in rows)
   else:parity=None
   d=dict(work=sum(x['work']for x in rows),wall=sum(x['seconds']['wallIncludingSetup']for x in rows),searchWall=sum(x['seconds']['wall']for x in rows),setup=sum(x['seconds']['setup']for x in rows),ranking=sum(x['seconds'].get('ranking',0.)for x in rows),filter=sum(x['seconds'].get('filter',0.)for x in rows),rankedStates=sum(x['counts'].get('rankedStates',0)for x in rows),workMismatchesVsOriginal=parity,rows=rows if i==0 else None)
   output[k].append(d);print(k,i,{j:v for j,v in d.items()if j!='rows'},flush=True)
 result={k:dict(work=v[0]['work'],workMismatchesVsOriginal=v[0]['workMismatchesVsOriginal'],rankedStates=v[0]['rankedStates'],median={q:statistics.median(r[q]for r in v)for q in ('wall','searchWall','setup','ranking','filter')},runs=v)for k,v in output.items()}
 for k,v in result.items():assert all(r['work']==v['work']for r in v['runs'])
 if a.compare_python:
  for k in ('symbolic',*models):
   assert [v['work']for v in result[k]['runs'][0]['rows']]==[v['work']for v in result['python-'+k]['runs'][0]['rows']], 'backend changed canonical tie ordering'
 out=dict(split=a.split,stableScoreRounding12=a.stable,scope='same frozen models, same GAC, same verifier; C++17 feature backend and separately optimized C++ scalar baseline; grammar no feature setup',backendSha256=hashlib.sha256(Path(__file__).with_name('post_gac_features.cpp').read_bytes()).hexdigest(),models={k:hashlib.sha256((a.suite/'models'/(k+'.npz')).read_bytes()).hexdigest()for k in models},results=result)
 a.out.write_text(json.dumps(out,indent=2)+'\n')
 for k,v in result.items():print(k,v['work'],v['workMismatchesVsOriginal'],v['median'])
if __name__=='__main__':main()
