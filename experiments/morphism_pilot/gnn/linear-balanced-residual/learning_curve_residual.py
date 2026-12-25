"""Prespecified nested train-only learning curve. No validation or test access while fitting."""
import argparse,hashlib,math,json
from pathlib import Path
import numpy as np
from scipy.special import expit
from post_gac_residual import load_jsonl,frontier_arrays,fit,predict,evaluate

def linear_scores(X,base,w,residual):return (base if residual else 0.)+np.tanh(X@w)

def fit_linear(train,seed=17,steps=400,residual=True):
 X0=train['X'];mu=X0.mean(axis=0);sd=X0.std(axis=0);sd[sd<1e-8]=1.;X=np.clip((X0-mu)/sd,-8,8)
 rng=np.random.default_rng(seed);w=rng.normal(0,.01,size=X.shape[1]);m=np.zeros_like(w);v=np.zeros_like(w);L,R,Y,W=[train[x]for x in ('L','R','Y','W')]
 if not len(L):raise ValueError('no informative training pair')
 W=W/W.sum();history=[]
 for t in range(1,steps+1):
  raw=X@w;r=np.tanh(raw);s=(train['base']if residual else 0.)+r;margin=Y*(s[R]-s[L]);loss=float(np.dot(W,np.logaddexp(0,-margin)))
  gs=np.zeros(len(X));pg=-W*Y*expit(-margin);np.add.at(gs,R,pg);np.add.at(gs,L,-pg);grad=X.T@(gs*(1-r*r))+1e-4*w
  m=.9*m+.1*grad;v=.999*v+.001*grad**2;w-=.007*(m/(1-.9**t))/(np.sqrt(v/(1-.999**t))+1e-8)
  if t==1 or t%50==0:history.append([t,loss])
 # Existing one-hidden-unit evaluator can emulate linear residual exactly? No: distinct model type encoded explicitly.
 return dict(linear=True,theta=w,mu=mu,sd=sd,hidden=0,residual=residual,seed=seed,steps=steps,trainLossHistory=history)

def linear_predict(data,model):
 X=np.clip((data['X']-model['mu'])/model['sd'],-8,8);return linear_scores(X,data['base'],model['theta'],model['residual'])

def main():
 p=argparse.ArgumentParser();p.add_argument('features',type=Path);p.add_argument('out',type=Path);p.add_argument('--cohorts',nargs='+',type=int,default=[30,60,120,480,1200]);p.add_argument('--steps',type=int,default=400);a=p.parse_args()
 gs=load_jsonl(a.features);assert gs and all(g['split']=='train'for g in gs)
 ids=list(dict.fromkeys(g['presentation']for g in gs));assert all(s>0 for s in a.cohorts);a.out.mkdir(parents=True,exist_ok=True)
 results={};missing=[]
 for n in a.cohorts:
  if n>len(ids):missing.append(n);continue
  cohort=ids[:n];allowed=set(cohort);data=frontier_arrays([g for g in gs if g['presentation']in allowed]);dest=a.out/str(n);dest.mkdir(exist_ok=True)
  if not len(data['L']):results[str(n)]=dict(presentations=n,status='no informative training pairs');continue
  out=dict(presentationIds=cohort,groups=len(data['groups']),rows=len(data['X']),pairs=len(data['L']),models=[],baseline=evaluate(data,data['base']))
  for arch in ('residual','mlp','linear-residual'):
   for seed in (17,71,271):
    m=(fit_linear if arch=='linear-residual'else fit)(data,seed=seed,steps=a.steps,residual=arch!='mlp');name=f'{arch}-{seed}'
    np.savez_compressed(dest/(name+'.npz'),**{k:v for k,v in m.items()if k!='trainLossHistory'});score=(linear_predict if arch=='linear-residual'else predict)(data,m)
    out['models'].append(dict(name=name,history=m['trainLossHistory'],train=evaluate(data,score)));print(n,name,out['models'][-1]['train']['totalWork'],flush=True)
  (dest/'report.json').write_text(json.dumps(out,indent=2)+'\n');results[str(n)]={k:v for k,v in out.items()if k not in ('models','baseline')}
 final=dict(inputSha256=hashlib.sha256(a.features.read_bytes()).hexdigest(),cohorts=results,unavailableCohorts=missing,fixedSteps=a.steps,scope='family-heldout test unchanged; nested physical prelabel cohort order: base120 then extension360 then extension720; presentation IDs fixed before labels; 400 full batch Adam steps per cohort, compute grows with data size; same three seeds every architecture; no model selection')
 (a.out/'CURVE_PROTOCOL.json').write_text(json.dumps(final,indent=2)+'\n')
if __name__=='__main__':main()
