"""Frozen learning curve complete-frontier evaluation; no fitting or test selection."""
import argparse,json,collections,hashlib
from pathlib import Path
import numpy as np
from post_gac_residual import load_jsonl,frontier_arrays,predict,evaluate,difference
from evaluate_post_gac_residual import load_model
from compiled_post_gac import CompiledFeatures

def main():
 p=argparse.ArgumentParser();p.add_argument('features',type=Path);p.add_argument('manifest',type=Path);p.add_argument('curve',type=Path);p.add_argument('pairScores',type=Path);p.add_argument('out',type=Path);p.add_argument('--split',choices=['validation','test'],required=True);a=p.parse_args()
 gs=load_jsonl(a.features);assert gs and all(g['split']==a.split for g in gs);data=frontier_arrays(gs);specs={v['id']:v for v in json.loads(a.manifest.read_text())['presentations']};assert all(v['split']==a.split for v in specs.values());comp={k:CompiledFeatures([(tuple(t['scope']),np.asarray(t['allowedRows'],np.int64))for t in s['tables']])for k,s in specs.items()}
 pair={x['id']:x['priority']for x in load_jsonl(a.pairScores)};rows=[c for g in gs for c in g['children']]
 exact=[]
 for g in gs:
  exact.extend(comp[g['presentation']].exact_priority(c['propagatedDomains'])[0]for c in g['children'])
 def ordinal(scores):
  out=np.zeros(len(rows),float)
  for g,idx in data['groups']:
   if not len(idx):continue
   ix=sorted(idx,key=lambda i:(-exact[i],-round(float(scores[i]),12),rows[i]['candidate']))
   # Equal exact+learned score pairs remain ties; ordinal gaps are not calibrated/logistic probabilities.
   last=None;position=0
   for j,i in enumerate(ix):
    z=(exact[i],round(float(scores[i]),12));position=j if z!=last else position;out[i]=len(ix)-position;last=z
  return out
 zero=np.zeros(len(rows));score={'grammar':zero,'symbolic':data['base'],'exact-symbolic':ordinal(zero),'pair':np.asarray([pair[c['id']]for c in rows])}
 base={k:evaluate(data,v)for k,v in score.items()};results={};cohorts=sorted((d for d in a.curve.iterdir()if d.is_dir()and d.name.isdigit()),key=lambda d:int(d.name))
 for d in cohorts:
  report=json.loads((d/'report.json').read_text());assert set(report['presentationIds']).isdisjoint(specs);out={}
  for f in sorted(d.glob('*.npz')):
   m=load_model(f);s=predict(data,m);v=evaluate(data,np.round(s,12));t=evaluate(data,ordinal(s));v['vsSymbolic']=difference(v,base['symbolic']);t['vsExactSymbolic']=difference(t,base['exact-symbolic']);t.pop('weightedLogisticLoss',None)
   out[f.stem]=dict(modelSha256=hashlib.sha256(f.read_bytes()).hexdigest(),full=v,tieOnly=t)
   print(d.name,f.stem,v['totalWork'],t['totalWork'],flush=True)
  results[d.name]=out
 base['exact-symbolic'].pop('weightedLogisticLoss',None);base['pair'].pop('weightedLogisticLoss',None)
 a.out.write_text(json.dumps(dict(split=a.split,featuresSha256=hashlib.sha256(a.features.read_bytes()).hexdigest(),baselines=base,models=results),indent=2)+'\n')
if __name__=='__main__':main()
