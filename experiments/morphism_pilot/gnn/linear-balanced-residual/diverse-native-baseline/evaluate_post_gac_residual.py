"""Frozen test inference and real recursive GAC benchmark. No fitting or test selection."""
import argparse,hashlib,time,json,math,collections,random
from pathlib import Path
import numpy as np
from post_gac_residual import load_jsonl,frontier_arrays,predict,evaluate,difference,post_gac_features

def load_model(p):
 with np.load(p,allow_pickle=False)as f:
  m={k:f[k]for k in f.files}
 for k in ('hidden','seed','steps'):m[k]=int(m[k])
 m['residual']=bool(m['residual'])
 return m

def solve(spec,model=None,mode='symbolic',compiled=None,stable=False,tieOnly=False,maxRankDepth=2):
 setupStart=time.perf_counter()
 n=len(spec['domainSizes']);tables=[(tuple(t['scope']),np.asarray(t['allowedRows'],dtype=np.int64))for t in spec['tables']];maskrows=[(sc,rows,1<<rows)for sc,rows in tables]
 counts=collections.Counter();elapsed=collections.Counter();backend=compiled(tables) if compiled else None;degree=[sum(i in sc for sc,_ in tables)for i in range(n)];anchor=tuple((1<<v)-1 for v in spec['domainSizes'])
 def filter_(dom):
  st=time.perf_counter();d=list(dom);changed=True;counts['gacCalls']+=1
  while changed:
   changed=False
   for sc,rows,masks in maskrows:
    counts['tableProbes']+=1;valid=np.ones(len(rows),bool)
    for j,k in enumerate(sc):valid&=(masks[:,j]&d[k])!=0
    if not valid.any():elapsed['filter']+=time.perf_counter()-st;return None
    sel=masks[valid]
    for j,k in enumerate(sc):
     q=d[k]&int(np.bitwise_or.reduce(sel[:,j]));assert q
     if q!=d[k]:d[k]=q;changed=True
  elapsed['filter']+=time.perf_counter()-st;return tuple(d)
 def local_score(d):
  if backend is not None:return backend.scalar(d)
  s=0.
  for sc,rows,masks in maskrows:
   ok=np.ones(len(rows),bool)
   for j,k in enumerate(sc):ok&=(masks[:,j]&d[k])!=0
   num=int(ok.sum());den=math.prod(d[k].bit_count()for k in sc);assert num
   s+=math.log(num/den)
  return s
 def dfs(d,path):
  counts['expansions']+=1;i=min((k for k,m in enumerate(d)if m.bit_count()>1),key=lambda k:(d[k].bit_count(),-degree[k],k),default=None) if spec.get('mrv') else next((k for k,m in enumerate(d)if m.bit_count()>1),None)
  if i is None:
   witness=tuple(v.bit_length()-1 for v in d)
   assert all(any(np.array_equal(row,[witness[k]for k in scope])for row in rows)for scope,rows in tables), 'independent exact verification failed'
   return witness
  ch=[]
  for j in range(d[i].bit_length()):
   if d[i]>>j&1:
    q=filter_(d[:i]+(1<<j,)+d[i+1:])
    if q is not None:ch.append((j,q))
  if len(ch)>1 and mode!='grammar':
   t=time.perf_counter()
   if tieOnly:
    if backend is None:raise ValueError('exact ties require compiled counts backend')
    exact=[backend.exact_priority(q)for j,q in ch];base=np.asarray([bb for _,bb in exact]);z=(base-base.mean())/max(.25,float(base.std()));blocks=collections.defaultdict(list)
    for k,(ratio,_) in enumerate(exact):blocks[ratio].append(k)
    learned=np.zeros(len(ch));tied=[i for ix in blocks.values() if len(ix)>1 for i in ix];eligible=tied if mode!='symbolic' and len(path)<=maxRankDepth else []
    counts['primaryTiedStates']+=len(tied);counts['tieEligibleStates']+=len(eligible);counts['exactPrimaryStates']+=len(ch)
    if eligible:
     parent=anchor if spec.get('rootAnchor')else d
     X=np.asarray([np.r_[backend(ch[k][1],parent,[*path,i])[0],z[k],len(ch)]for k in eligible]);learned[eligible]=predict(dict(X=X,base=z[eligible]),model)
    s=[(ratio,round(float(learned[k]),12))for k,(ratio,_) in enumerate(exact)]
   elif mode=='symbolic':s=[local_score(q)for j,q in ch]
   else:
    f=[];b=[]
    for j,q in ch:
     parent=anchor if spec.get('rootAnchor')else d
     x,bb=backend(q,parent,[*path,i]) if backend is not None else post_gac_features(q,tables,parent,[*path,i]);f.append(x);b.append(bb)
    base=np.asarray(b);z=(base-base.mean())/max(.25,float(base.std()));X=np.asarray([np.r_[x,zz,len(ch)]for x,zz in zip(f,z)])
    s=predict(dict(X=X,base=z),model)
   elapsed['ranking']+=time.perf_counter()-t;counts['rankedStates']+=len(ch);counts['rankedFrontiers']+=1
   if tieOnly:ch=[v for _,v in sorted(zip(s,ch),key=lambda p:(-p[0][0],-p[0][1],p[1][0]))]
   else:ch=[v for _,v in sorted(zip(s,ch),key=lambda p:(-round(float(p[0]),12) if stable else -p[0],p[1][0]))]
  for j,q in ch:
   w=dfs(q,[*path,i]);
   if w is not None:return w
  return None
 start=time.perf_counter();setup=start-setupStart;root=filter_(tuple((1<<v)-1 for v in spec['domainSizes']));w=None if root is None else dfs(root,[]);wall=time.perf_counter()-start
 expected=spec.get('fullSolutions',spec.get('hasSolution'))
 if expected is not None:assert bool(expected)==(w is not None)
 return dict(id=spec['id'],h=int(w is not None),witness=w,work=counts['expansions']+counts['gacCalls']-1,counts=dict(counts),seconds=dict(elapsed)|{'wall':wall,'setup':setup,'wallIncludingSetup':wall+setup})

def main():
 p=argparse.ArgumentParser();p.add_argument('features',type=Path);p.add_argument('models',type=Path);p.add_argument('manifest',type=Path);p.add_argument('out',type=Path);p.add_argument('--recursive',action='store_true');p.add_argument('--split',choices=['test','validation'],default='test');p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
 gs=load_jsonl(a.features);assert gs and all(v['split']==a.split for v in gs)
 train_report=json.loads((a.models/'report.json').read_text());data=frontier_arrays(gs)
 assert set(train_report['baselines']['train']['symbolic']['byPresentation']).isdisjoint({g['presentation']for g in gs})
 if a.split=='test' and 'validation'in train_report['baselines']:assert set(train_report['baselines']['validation']['symbolic']['byPresentation']).isdisjoint({g['presentation']for g in gs})
 models={p.stem:load_model(p)for p in sorted(a.models.glob('*.npz'))};scores={'grammar':np.zeros(len(data['base'])),'symbolic':data['base']}
 specs=[v for v in json.loads(a.manifest.read_text())['presentations']if v['split']==a.split]
 assert {x['id']for x in specs}>={g['presentation']for g in gs}
 for k,v in models.items():scores[k]=predict(data,v)
 out=dict(split=a.split,featuresSha256=hashlib.sha256(a.features.read_bytes()).hexdigest(),models={k:hashlib.sha256((a.models/(k+'.npz')).read_bytes()).hexdigest()for k in models},frontiers={k:evaluate(data,v)for k,v in scores.items()})
 for k,v in out['frontiers'].items():v['vsSymbolic']=difference(v,out['frontiers']['symbolic'])
 if a.recursive:
  report=collections.defaultdict(list);rng=random.Random(49279)
  for rep in range(a.repeats):
   order=list(scores);rng.shuffle(order)
   for k in order:
    rows=[solve(spec,models.get(k),k if k in ('grammar','symbolic')else 'learned')for spec in specs];report[k].append(rows)
    print(k,'rep',rep,'work',sum(x['work']for x in rows),'wall',sum(x['seconds']['wall']for x in rows),flush=True)
  ref={r['id']:r['h']for r in report['grammar'][0]}
  for k,rr in report.items():
   for rows in rr:assert {r['id']:r['h']for r in rows}==ref
   assert all([x['work']for x in rows]==[x['work']for x in rr[0]]for rows in rr)
  out['recursive']={k:dict(totalWork=sum(x['work']for x in rr[0]),wallSeconds=[sum(x['seconds']['wall']for x in rows)for rows in rr],filterSeconds=[sum(x['seconds'].get('filter',0.)for x in rows)for rows in rr],rankingSeconds=[sum(x['seconds'].get('ranking',0.)for x in rows)for rows in rr],perPresentation=rr[0])for k,rr in report.items()}
 a.out.write_text(json.dumps(out,indent=2)+'\n')
 for k,v in out['frontiers'].items():print(k,v['totalWork'],v['weightedConcordance'],v['weightedLogisticLoss'],v['vsSymbolic'])
if __name__=='__main__':main()
