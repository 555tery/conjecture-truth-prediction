"""Summarize every seed without selecting winners; aggregate by cohort and architecture."""
import argparse,json,statistics,collections
from pathlib import Path
import numpy as np

def main():
 p=argparse.ArgumentParser();p.add_argument('frontiers',type=Path);p.add_argument('recursive',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 f=json.loads(a.frontiers.read_text());r=json.loads(a.recursive.read_text());baseF=f['baselines'];baseR=r['results'];out=dict(baselines={'frontiers':{k:{j:v[j]for j in ('totalWork','oracleWork','pairCount','weightedConcordance')}for k,v in baseF.items()},'recursive':{k:{j:baseR[k][j]for j in ('work','median')}for k in ('grammar','symbolic','exact-symbolic','pair')}},cohorts={})
 for cohort,models in f['models'].items():
  groups=collections.defaultdict(list)
  for name,v in models.items():
   arch=name.rsplit('-',1)[0];groups[arch].append((name,v))
  out['cohorts'][cohort]={}
  for arch,ms in groups.items():
   z={}
   for mode in ('full','tieOnly'):
    vals=[]
    for name,v in ms:
     rc=baseR[('tie/'if mode=='tieOnly'else '')+cohort+'/'+name];q=v[mode]
     vals.append(dict(seed=int(name.rsplit('-',1)[1]),frontierWork=q['totalWork'],frontierConcordance=q['weightedConcordance'],recursiveWork=rc['work'],wall=rc['median']['wall'],ranking=rc['median']['rank'],inferenceStates=rc['inferenceStates']))
    z[mode]={'seeds':vals,'mean':{key:statistics.mean(v[key]for v in vals)for key in vals[0]if key!='seed'},'minMax':{key:[min(v[key]for v in vals),max(v[key]for v in vals)]for key in ('frontierWork','recursiveWork','wall')}}
   out['cohorts'][cohort][arch]=z
 a.out.write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({n:{a:{m:{k:round(v,5)for k,v in s['mean'].items()}for m,s in z.items()}for a,z in aa.items()}for n,aa in out['cohorts'].items()},indent=2))
if __name__=='__main__':main()
