"""All predeclared frozen learning-curve checkpoints, exact recursive verification and paired timing."""
import argparse,collections,hashlib,json,random,statistics
from pathlib import Path
from evaluate_post_gac_residual import solve,load_model
from compiled_post_gac import CompiledFeatures
from compiled_pair_factor import CompiledPair
class PairRanker(CompiledPair):
 def scalar(self,d):return self.pair(d)[0]

def main():
 p=argparse.ArgumentParser();p.add_argument('manifest',type=Path);p.add_argument('curve',type=Path);p.add_argument('out',type=Path);p.add_argument('--split',choices=['validation','test'],default='test');p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
 specs=[x for x in json.loads(a.manifest.read_text())['presentations']if x['split']==a.split];assert specs
 lock=json.loads((a.curve/'FROZEN_CHECKPOINTS.json').read_text());models={}
 for n,meta in lock.items():
  for file,sha in meta['checkpoints'].items():
   p=a.curve/n/file;assert hashlib.sha256(p.read_bytes()).hexdigest()==sha;models[n+'/'+p.stem]=load_model(p)
 order=['grammar','symbolic','exact-symbolic','pair',*models,*('tie/'+k for k in models)];rng=random.Random(82615);results={k:[]for k in order};truth=None
 for rep in range(a.repeats):
  rng.shuffle(order)
  for name in order:
   k=name.removeprefix('tie/');m=models.get(k);mode='grammar'if k=='grammar'else ('learned'if m else 'symbolic');compiled=None if k=='grammar'else PairRanker if k=='pair'else CompiledFeatures
   rows=[solve(s,m,mode,compiled,stable=True,tieOnly=name.startswith('tie/')or name=='exact-symbolic',maxRankDepth=2)for s in specs]
   t={r['id']:r['h']for r in rows}
   if truth is None:truth=t
   assert t==truth
   item=dict(work=sum(r['work']for r in rows),wall=sum(r['seconds']['wallIncludingSetup']for r in rows),setup=sum(r['seconds']['setup']for r in rows),filter=sum(r['seconds'].get('filter',0.)for r in rows),rank=sum(r['seconds'].get('ranking',0.)for r in rows),rankedStates=sum(r['counts'].get('rankedStates',0)for r in rows),exactPrimaryTies=sum(r['counts'].get('primaryTiedStates',0)for r in rows),inferenceStates=sum(r['counts'].get('tieEligibleStates',0)for r in rows)if name.startswith('tie/') else sum(r['counts'].get('rankedStates',0)for r in rows)if m else 0,perPresentation={r['id']:r['work']for r in rows})
   if results[name]:assert item['perPresentation']==results[name][0]['perPresentation']
   results[name].append(item);print(name,rep,item['work'],round(item['wall'],4),item['inferenceStates'],flush=True)
   a.out.with_suffix('.partial.json').write_text(json.dumps(dict(completedRuns=sum(map(len,results.values())),expectedRuns=len(order)*a.repeats,results=results),indent=2)+'\n')
 by={k:dict(work=v[0]['work'],rankedStates=v[0]['rankedStates'],exactPrimaryTies=v[0]['exactPrimaryTies'],inferenceStates=v[0]['inferenceStates'],median={q:statistics.median(r[q]for r in v)for q in ('wall','setup','filter','rank')},runs=v)for k,v in results.items()}
 out=dict(split=a.split,scope='same exact GAC and fixed variable order, all candidates retained, leaf verifier independent, stable 12-digit score ties; all 45 frozen checkpoints full and tie-only; exact rational primary tie mode scores only tied descendants at parent depth<=2; compiled exact scalar and compiled stronger pair comparator; no model selection',preservedCheckpointLockSha256=hashlib.sha256((a.curve/'FROZEN_CHECKPOINTS.json').read_bytes()).hexdigest(),models=len(models),presentations=len(specs),verifiedPositives=sum(truth.values()),repeats=a.repeats,results=by)
 a.out.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
