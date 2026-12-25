"""Frozen prospective switch test, true recursive MRV/GAC search, exact verifier."""
import argparse,collections,hashlib,json,random,time,math,itertools
from pathlib import Path
import numpy as np
from post_gac_residual import load_jsonl,frontier_arrays,predict,evaluate,difference,post_gac_features
from evaluate_post_gac_residual import solve,load_model

def rank_root(case,model,mode):
 d=((1<<case['q'])-1,)*case['n'];tables=[[(tuple(sc),np.asarray(rows,np.int64))for sc,rows in zip(case['scopes'],T)]for T in case['gateTables']]
 def score(T):return sum(math.log(len(rows)/math.prod(d[i].bit_count()for i in sc))for sc,rows in T)
 b=np.array([score(T)for T in tables]);z=(b-b.mean())/max(.25,float(b.std()))
 if mode=='grammar':return list(range(len(tables)))
 if mode=='symbolic':s=z
 elif mode=='pair':
  # Stronger exact comparator: all pair-factor joins on common variables.
  s=[]
  for T in tables:
   v=0.
   for (a,A),(b,B) in itertools.combinations(T,2):
    inter=sorted(set(a)&set(b))
    if not inter:continue
    aa=collections.Counter(tuple(row[a.index(i)]for i in inter)for row in A);bb=collections.Counter(tuple(row[b.index(i)]for i in inter)for row in B);num=sum(m*bb[k]for k,m in aa.items())
    v+=math.log(num/math.prod(d[i].bit_count()for i in set(a)|set(b))) if num else -1e9
   s.append(v)
 else:
  x=np.array([np.r_[post_gac_features(d,T,d,())[0],zz,len(tables)]for T,zz in zip(tables,z)])
  s=predict(dict(X=x,base=z),model)
 return sorted(range(len(tables)),key=lambda i:(-s[i],i))

def run_case(case,model,mode):
 start=time.perf_counter();order=rank_root(case,model,mode);rank=time.perf_counter()-start;work=1+len(order);filter_sec=0.;mh=0;witness=None;visited=[]
 # Gate root propagation is guaranteed not to prune by generator; explicitly reverify each conditional branch
 # with same GAC when visited. Gate checks counted for all four candidates, no cached outcomes.
 for i in order:
  spec=dict(id=case['id']+':'+str(i),domainSizes=[case['q']]*case['n'],tables=[dict(scope=s,allowedRows=T)for s,T in zip(case['scopes'],case['gateTables'][i])],mrv=True,rootAnchor=True)
  r=solve(spec,model,mode if mode in ('grammar','symbolic')else ('symbolic'if mode=='pair'else 'learned'));work+=r['work'];filter_sec+=r['seconds'].get('filter',0.);rank+=r['seconds'].get('ranking',0.);visited.append(i)
  if r['h']:mh=1;witness=[i,r['witness']];break
 return dict(id=case['id'],h=mh,witness=witness,work=work,filterSeconds=filter_sec,rankingSeconds=rank,wallSeconds=time.perf_counter()-start,visited=visited)

def main():
 p=argparse.ArgumentParser();p.add_argument('suite',type=Path);p.add_argument('features',type=Path);p.add_argument('models',type=Path);p.add_argument('out',type=Path);p.add_argument('--split',choices=['validation','test'],default='test');p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
 gs=load_jsonl(a.features);assert gs and all(g['split']==a.split for g in gs);data=frontier_arrays(gs)
 raw=[g for g in load_jsonl(a.suite/'frontiers.jsonl')if g['split']==a.split];other={c['id']:c for g in raw for c in g['children']};assert all(c['id']in other for g in gs for c in g['children'])
 models={p.stem:load_model(p)for p in sorted(a.models.glob('*.npz'))};score={'grammar':np.zeros(len(data['base'])),'symbolic':data['base']}
 score.update({k:predict(data,m)for k,m in models.items()})
 # Preserve exact stronger comparator rows in offline frontier diagnostic, including PC rejection.
 byrow=[c for g in gs for c in g['children']]
 score['pair']=np.array([other[c['id']]['pair']for c in byrow]);score['pathConsistency']=np.array([other[c['id']]['pc']+(-1e10 if not other[c['id']]['pc_ok']else 0)for c in byrow]);
 # For PC exact priority, normalize to preserve lexicographic PC then pair tie break.
 score['pathConsistency']=np.asarray([other[c['id']]['pc']+1e-10*other[c['id']]['pair']-1e10*(1-other[c['id']]['pc_ok'])for c in byrow])
 out=dict(split=a.split,featuresSha256=hashlib.sha256(a.features.read_bytes()).hexdigest(),models={k:hashlib.sha256((a.models/(k+'.npz')).read_bytes()).hexdigest()for k in models},frontiers={k:evaluate(data,v)for k,v in score.items()})
 for k,v in out['frontiers'].items():v['vsSymbolic']=difference(v,out['frontiers']['symbolic'])
 cases=[c for c in json.loads((a.suite/'cases.json').read_text())if c['split']==a.split];rep=collections.defaultdict(list);rng=random.Random(49279)
 # Root + every recursive finite solver call. Pair comparator at root only; no false claim of fully recursive pair/PC here.
 for j in range(a.repeats):
  order=['grammar','symbolic','pair',*models];rng.shuffle(order)
  for k in order:
   rows=[run_case(c,models.get(k),k if k in ('grammar','symbolic','pair')else 'learned')for c in cases];rep[k].append(rows)
   print(k,'rep',j,'work',sum(x['work']for x in rows),'wall',sum(x['wallSeconds']for x in rows),flush=True)
 truth={r['id']:r['h']for r in rep['grammar'][0]}
 for k,rr in rep.items():
  for rows in rr:assert {r['id']:r['h']for r in rows}==truth
 out['recursive']={k:dict(totalWork=sum(x['work']for x in rr[0]),wallSeconds=[sum(x['wallSeconds']for x in rows)for rows in rr],filterSeconds=[sum(x['filterSeconds']for x in rows)for rows in rr],rankingSeconds=[sum(x['rankingSeconds']for x in rows)for rows in rr],perPresentation=rr[0])for k,rr in rep.items()}
 a.out.write_text(json.dumps(out,indent=2)+'\n')
 for k,v in out['frontiers'].items():print(k,v['totalWork'],v['weightedConcordance'],v['weightedLogisticLoss'],v['vsSymbolic'])
if __name__=='__main__':main()
