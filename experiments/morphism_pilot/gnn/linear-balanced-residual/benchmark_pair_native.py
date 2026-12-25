"""Independent exact pair score parity on train/validation, and stable matched runtime."""
import argparse,gzip,hashlib,importlib.util,json,random,statistics,time
from pathlib import Path
from compiled_pair_factor import CompiledPair
from compiled_post_gac import CompiledFeatures
from evaluate_post_gac_residual import solve
class PairRanker(CompiledPair):
 def scalar(self,d):return self.pair(d)[0]

def main():
 p=argparse.ArgumentParser();p.add_argument('manifest',type=Path);p.add_argument('frontiers',type=Path);p.add_argument('out',type=Path);p.add_argument('--repeats',type=int,default=3);p.add_argument('--split',choices=['validation','test'],default='test');a=p.parse_args()
 specs=json.loads(a.manifest.read_text())['presentations'];train={v['id']:[(tuple(t['scope']),tuple(map(tuple,t['allowedRows'])))for t in v['tables']]for v in specs if v['split']in ('train','validation')}
 sp=importlib.util.spec_from_file_location('pair',Path(__file__).with_name('residual-pair-factor.py'));pf=importlib.util.module_from_spec(sp);sp.loader.exec_module(pf);comp={k:CompiledPair(v)for k,v in train.items()};error=0.;rows=0
 with gzip.open(a.frontiers,'rt')as f:
  for ln in f:
   g=json.loads(ln)
   if g['split']not in ('train','validation'):continue
   for c in g['children']:
    pid=g['presentation'];d=c['propagatedDomains'];x=comp[pid].pair(d);y=pf.score(train[pid],tuple(pf.bits(v)for v in d));assert x[3:]==y[3:5];error=max(error,max(abs(b-z)for b,z in zip(x,y)if isinstance(b,float)));assert error<1e-10;rows+=1
 result={k:[]for k in ('grammar','symbolic','pair')};rng=random.Random(82615)
 for rep in range(a.repeats):
  order=list(result);rng.shuffle(order)
  for k in order:
   results=[solve(v,mode='grammar'if k=='grammar'else 'symbolic',compiled=None if k=='grammar'else CompiledFeatures if k=='symbolic'else PairRanker,stable=True)for v in specs if v['split']==a.split]
   r=dict(work=sum(x['work']for x in results),wall=sum(x['seconds']['wallIncludingSetup']for x in results),ranking=sum(x['seconds'].get('ranking',0.)for x in results),filter=sum(x['seconds']['filter']for x in results),rows=results if rep==0 else None);result[k].append(r);print(k,rep,{j:v for j,v in r.items()if j!='rows'},flush=True)
 truth={v['id']:v['h']for v in result['grammar'][0]['rows']}
 for k,v in result.items():assert all(r['work']==v[0]['work']for r in v) and {x['id']:x['h']for x in v[0]['rows']}==truth
 out=dict(scope='compiled same pair overlap score, no pruning, same GAC and stable 12-digit tie; parity only train/validation',parityRows=rows,maxScoreError=error,backendSha256=hashlib.sha256(Path(__file__).with_name('compiled_pair_factor.cpp').read_bytes()).hexdigest(),results={k:dict(work=v[0]['work'],median={q:statistics.median(r[q]for r in v)for q in ('wall','ranking','filter')},runs=v)for k,v in result.items()})
 print({k:(v['work'],v['median'])for k,v in out['results'].items()});a.out.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
