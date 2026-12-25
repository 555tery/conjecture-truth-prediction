"""Anonymous post-GAC residual priority. Exact verifier remains independent.
No global witness counts, labels, or measured DFS cost enter feature extraction.
"""
import argparse, hashlib, gzip, json, math, itertools, collections
from pathlib import Path
import numpy as np
from scipy.special import expit


def load_jsonl(path):
    op = gzip.open if str(path).endswith('.gz') else open
    with op(path, 'rt') as f:
        return [json.loads(row) for row in f if row.strip()]


def stats(xs):
    a = np.asarray(list(xs), dtype=float)
    if not len(a): return [0.] * 7
    return [float(a.mean()), float(a.std()), float(a.min()), float(a.max()), *map(float,np.quantile(a,[.25,.5,.75]))]


def post_gac_features(domains, tables, parent_domains=None, assigned=()):
    """domains: bitmasks; tables: (ordered variable scope, allowed-row ndarray).
    Masks are never numeric inputs. Only set cardinalities and invariant local support/co-occurrence are used.
    Caller must supply the actual post-GAC domains, not hypothetical completions.
    """
    d=tuple(map(int,domains)); n=len(d)
    if not n or min(d)<=0:raise ValueError('only nonempty GAC-survivor domains')
    p=tuple(map(int,parent_domains)) if parent_domains is not None else d
    if len(p)!=n or any(x&y!=x for x,y in zip(d,p)):raise ValueError('not a propagated refinement')
    assigned=set(assigned)
    sz=np.asarray([x.bit_count() for x in d],float); psz=np.asarray([x.bit_count() for x in p],float)
    deg=np.zeros(n); active_deg=np.zeros(n); logs=[]; alllogs=[]; arities=[]; row_sizes=[]; overlap=[]
    supportmean=[]; supportstd=[]; supportmin=[]; supportmax=[]; var_support=[[] for _ in d]
    for scope,rows in tables:
        scope=tuple(scope);r=np.asarray(rows,dtype=np.int64)
        if r.ndim!=2 or r.shape[1]!=len(scope) or not len(scope):raise ValueError('bad table')
        yes=np.ones(len(r),bool)
        for j,i in enumerate(scope):yes&=((d[i]>>r[:,j])&1)!=0
        good=r[yes];num=len(good);den=math.prod(int(sz[i]) for i in scope)
        if num<=0 or num>den:raise ValueError('GAC-inconsistent state or duplicate rows')
        log=math.log(num/den);alllogs.append(log);deg[list(scope)]+=1
        if len(scope)<2:continue
        logs.append(log);arities.append(len(scope));row_sizes.append(math.log1p(num))
        if sum(sz[i]>1 for i in scope)>1:active_deg[list(scope)]+=1
        for j,k in itertools.combinations(range(len(scope)),2):
            overlap.append(len(np.unique(good[:,[j,k]],axis=0))/(sz[scope[j]]*sz[scope[k]]))
        for j,i in enumerate(scope):
            c=np.unique(good[:,j],return_counts=True)[1]/num
            if len(c)!=int(sz[i]):raise ValueError('not a GAC fixed point')
            normalized=c*sz[i]; supportmean.append(float(normalized.mean()));supportstd.append(float(normalized.std()));supportmin.append(float(normalized.min()));supportmax.append(float(normalized.max()))
            var_support[i].append(float(normalized.min()))
    residual=[float(min(x)) if x else 1. for x in var_support]
    # Active, non-forced variables matter for the next exact search, not names or index.
    active=sz>1; reductions=np.log(psz/sz)
    f=[math.log1p(n),math.log1p(len(tables)),float(active.mean()),float(len(assigned)/n),
       float(np.log(sz).sum()),float(np.log(psz).sum()),float(reductions.sum()),float((reductions>0).mean()),float(sum(alllogs)),float((np.asarray(alllogs)==0).mean()) if alllogs else 0.,float(np.dot(active,active_deg)),float(np.dot(active,deg))]
    by=[sz,np.log(sz),sz[active],psz, reductions,deg,active_deg,active_deg[active],logs,arities,row_sizes,overlap,supportstd,supportmin,supportmax,residual, np.asarray(residual)[active]]
    for x in by:f+=stats(x)
    return np.asarray(f,dtype=np.float64),float(sum(alllogs))


def frontier_arrays(groups):
    """Metadata contract: group children id,candidate,h,c,priority,features; exact complete frontier."""
    rows=[]; base=[]; indexed=[]; pair_l=[];pair_r=[];pair_y=[];pair_w=[];seen=set()
    for g in groups:
        if not g.get('completeSurvivorObserved',False):raise ValueError('incomplete frontier')
        children=g['children']; domain=g.get('soundSurvivorDomain',[v['candidate'] for v in children])
        if sorted(domain)!=sorted(v['candidate'] for v in children) or len(set(domain))!=len(domain):raise ValueError('not exact survivor domain')
        if any(c['id'] in seen for c in children):raise ValueError('duplicate child row')
        seen.update(c['id'] for c in children)
        if not children:indexed.append((g,np.asarray([],int)));continue
        b=np.asarray([v['priority'] for v in children],float)
        # Positive scale preserves exact baseline order; floor .25 prevents amplification of numerical noise.
        z=(b-b.mean())/max(.25,float(b.std()))
        start=len(rows); idx=np.arange(start,start+len(children));indexed.append((g,idx))
        for k,c in enumerate(children):
            if c['h'] not in (0,1) or c['c']<1 or c.get('survivesLocalFilter',True) is not True:raise ValueError('bad exact outcome/cost')
            f=np.asarray(c['features'],float)
            if not np.all(np.isfinite(f)):raise ValueError('bad derived feature')
            rows.append(np.r_[f,z[k],len(children)])
            base.append(z[k])
        pairs=[]
        for i,j in itertools.combinations(range(len(children)),2):
            a,c=children[i],children[j]
            delta=c['h']*a['c']-a['h']*c['c']
            if delta:pairs.append((start+i,start+j,1 if delta>0 else -1,math.log1p(abs(delta))))
        total=sum(v[3] for v in pairs)
        for i,j,y,w in pairs:pair_l.append(i);pair_r.append(j);pair_y.append(y);pair_w.append(w/total)
    return dict(X=np.asarray(rows),base=np.asarray(base),groups=indexed,L=np.asarray(pair_l,int),R=np.asarray(pair_r,int),Y=np.asarray(pair_y,float),W=np.asarray(pair_w,float))


def model_score(X,base,theta,hidden,residual=True):
    d=X.shape[1];weights=theta[:d*hidden].reshape(d,hidden);bias=theta[d*hidden:d*hidden+hidden];out=theta[-hidden:]
    H=np.tanh(X@weights+bias);raw=H@out
    r=np.tanh(raw)
    return (base if residual else 0.)+r, H, r


def fit(train,hidden=24,seed=17,steps=400,residual=True):
    X0=train['X'];mu=X0.mean(axis=0);sd=X0.std(axis=0);sd[sd<1e-8]=1.
    X=np.clip((X0-mu)/sd,-8,8);d=X.shape[1];rng=np.random.default_rng(seed)
    theta=np.r_[rng.normal(0,1/math.sqrt(d),d*hidden),np.zeros(hidden),rng.normal(0,.01,hidden)]
    m=np.zeros_like(theta);v=np.zeros_like(theta);L,R,Y,W=[train[x] for x in ('L','R','Y','W')]
    if not len(L):raise ValueError('no informative training pair')
    W=W/W.sum()
    history=[]
    for t in range(1,steps+1):
        s,H,r=model_score(X,train['base'],theta,hidden,residual)
        margin=Y*(s[R]-s[L]); loss=float(np.dot(W,np.logaddexp(0,-margin)))
        gs=np.zeros(len(X));pairgrad=-W*Y*expit(-margin)
        np.add.at(gs,R,pairgrad);np.add.at(gs,L,-pairgrad)
        ge=gs*(1-r*r);out=theta[-hidden:];gz=(ge[:,None]*out[None,:])*(1-H*H)
        grad=np.r_[(X.T@gz).ravel(),gz.sum(axis=0),H.T@ge]+1e-4*theta
        m=.9*m+.1*grad;v=.999*v+.001*grad**2
        theta-=.007*(m/(1-.9**t))/(np.sqrt(v/(1-.999**t))+1e-8)
        if t==1 or t%50==0:history.append([t,loss])
    return dict(theta=theta,mu=mu,sd=sd,hidden=hidden,residual=residual,seed=seed,steps=steps,trainLossHistory=history)


def predict(data,model):
    X=np.clip((data['X']-model['mu'])/model['sd'],-8,8)
    if model.get('linear',False):return (data['base']if model['residual']else 0.)+np.tanh(X@model['theta'])
    return model_score(X,data['base'],model['theta'],model['hidden'],model['residual'])[0]


def evaluate(data,score):
    L,R,Y,W=[data[x]for x in ('L','R','Y','W')];margin=Y*(score[R]-score[L]);nz=len(L)
    result=dict(pairCount=nz,weightedLogisticLoss=float(np.dot(W,np.logaddexp(0,-margin))/W.sum()) if nz else None,weightedConcordance=float(np.dot(W,(margin>1e-12)+.5*(np.abs(margin)<=1e-12))/W.sum()) if nz else None)
    total=oracle=positive=ng=ns=0; by=collections.defaultdict(lambda:[0,0,0]);rows=[]
    for g,idx in data['groups']:
        cs=g['children'];order=sorted(range(len(cs)),key=lambda i:(-score[idx[i]],cs[i]['candidate']))
        opt=min((c['c']for c in cs if c['h']),default=sum(c['c']for c in cs))
        work=0
        for i in order:
            work+=cs[i]['c']
            if cs[i]['h']:break
        solvable=any(c['h']for c in cs);total+=work;oracle+=opt;ng+=1;ns+=int(solvable);positive+=work*int(solvable)
        p=by[g['presentation']];p[0]+=work;p[1]+=opt;p[2]+=1
        rows.append(dict(id=g['id'],work=work,oracle=opt,solvable=solvable,children=len(cs)))
    return result|dict(groups=ng,solvableGroups=ns,totalWork=total,positiveWork=positive,oracleWork=oracle,regret=total-oracle,byPresentation=dict(by),groupCosts=rows)


def difference(a,b):
    assert a['byPresentation'].keys()==b['byPresentation'].keys()
    delta=np.asarray([a['byPresentation'][k][0]-b['byPresentation'][k][0]for k in a['byPresentation']],float)
    rng=np.random.default_rng(20261225);boot=np.mean(rng.choice(delta,(10000,len(delta)),replace=True),axis=1)
    return dict(totalDifference=int(delta.sum()),presentationWins=int((delta<0).sum()),ties=int((delta==0).sum()),losses=int((delta>0).sum()),presentationMeanDelta95=list(map(float,np.quantile(boot,[.025,.975]))))


def main():
    p=argparse.ArgumentParser();p.add_argument('features',type=Path);p.add_argument('output',type=Path);p.add_argument('--steps',type=int,default=400);p.add_argument('--seeds',type=int,nargs='+',default=[17,71,271]);p.add_argument('--train-only',action='store_true');a=p.parse_args()
    groups=load_jsonl(a.features); parts={s:[g for g in groups if g['split']==s]for s in (('train',)if a.train_only else ('train','validation'))}
    if len(groups)!=sum(map(len,parts.values())):raise ValueError('only new train and validation rows allowed; test holdout forbidden')
    for key in ('presentation','family'):
        if not a.train_only and {g[key]for g in parts['train']} & {g[key]for g in parts['validation']}:raise ValueError('split leakage '+key)
    d={k:frontier_arrays(v)for k,v in parts.items()};out=dict(inputSha256=hashlib.sha256(a.features.read_bytes()).hexdigest(),models=[],baselines={})
    for key,z in d.items():out['baselines'][key]={'symbolic':evaluate(z,z['base']),'grammar':evaluate(z,np.zeros(len(z['base'])))}
    a.output.mkdir(exist_ok=True,parents=True)
    for residual in (True,False):
        for seed in a.seeds:
            mdl=fit(d['train'],seed=seed,steps=a.steps,residual=residual);name=('residual'if residual else 'mlp')+f'-{seed}'
            np.savez_compressed(a.output/(name+'.npz'),**{k:v for k,v in mdl.items()if k!='trainLossHistory'})
            record=dict(name=name,trainLossHistory=mdl['trainLossHistory'],metrics={k:evaluate(z,predict(z,mdl))for k,z in d.items()})
            if not a.train_only:record['validationDelta']=difference(record['metrics']['validation'],out['baselines']['validation']['symbolic'])
            out['models'].append(record)
            print(name,record.get('validationDelta',{'trainWork':record['metrics']['train']['totalWork']}),flush=True)
    (a.output/'report.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':main()
