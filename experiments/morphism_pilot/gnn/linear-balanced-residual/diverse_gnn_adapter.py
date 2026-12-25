import argparse,collections,hashlib,json,math,random,time
from pathlib import Path
import numpy as np
import torch
from torch import nn
from torch.nn import functional as F
import graph_model,occurrence_graph,occurrence_pair_graph,cost_regret_ranker,sibling_ranker,post_gac_residual
import diverse_loader as base

TRAIN=('train-edge-a','train-edge-b','train-perm-a','train-perm-b','train-order-a','train-order-b')
VAL=('validation-a','validation-b')
VARIANTS={
 'mlp':('mlp','log-group'),
 'v2':('v2','log-group'),
 'v3':('v3','log-group'),
 'v3context':('v3context','log-group'),
 'v3-absolute-group':('v3','abs-group'),
 'v3-absolute-batch':('v3','abs-batch'),
 'v3context-absolute-batch':('v3context','abs-batch'),
}
SEEDS=(17,71,271)
STEPS=400
MAX_GRAPHS=16
MAX_NODES=16000
LR=.001
ENCODING='diverse-occurrence-v2-v3-v1'
def source_hashes():
 modules=(graph_model,occurrence_graph,occurrence_pair_graph,cost_regret_ranker,sibling_ranker,post_gac_residual,base)
 return {Path(m.__file__).name:base.sha(Path(m.__file__)) for m in modules}|{Path(__file__).name:base.sha(Path(__file__))}
def load(root,split):
 names=TRAIN if split=='train' else VAL if split=='validation' else None
 if names is None:raise ValueError('test forbidden')
 folds=[base.load_fold(root/n,split,TRAIN,VAL,occurrence_pair_graph) for n in names]
 d=base.merge(folds);d['graphs_v3']={}
 for f in folds:
  assert not d['graphs_v3'].keys()&f['graphs_v3'].keys()
  d['graphs_v3'].update(f['graphs_v3'])
 assert set(d['graphs'])==set(d['graphs_v3'])
 assert len(d['presentations'])==(240 if split=='train' else 64)
 assert all(g.split==split for g in d['groups'])
 return d
def graph_embedding(model,b):
 h=model.encoder((b.x-model.feature_mean)/model.feature_std)
 degree=h.new_zeros(h.shape[0]).index_add_(0,b.dst,h.new_ones(b.dst.shape[0])).clamp_min(1).unsqueeze(1)
 for layer in model.layers:h=layer(h,b.src,b.dst,b.relation,degree)
 role,sizes=graph_model.invariant_pool(h,b.graph*graph_model.ROLE_COUNT+b.roles,b.count*graph_model.ROLE_COUNT)
 role=role.reshape(b.count,graph_model.ROLE_COUNT,-1);sizes=sizes.reshape(b.count,graph_model.ROLE_COUNT)
 source,target,mapping=role.unbind(dim=1)
 globally,counts=graph_model.invariant_pool(h,b.graph,b.count)
 return torch.cat((source,target,mapping,(source-target).abs(),source*target,globally,torch.log1p(sizes),torch.log1p(counts).unsqueeze(1)),dim=1)
class ContextGraph(graph_model.GraphModel):
 def __init__(self,hidden=32,layers=3,dropout=.1):
  super().__init__(hidden=hidden,layers=layers,dropout=dropout)
  dim=12*hidden+4
  self.head=nn.Sequential(nn.Linear(dim*3,2*hidden),nn.GELU(),nn.Dropout(dropout),nn.Linear(2*hidden,hidden),nn.GELU(),nn.Linear(hidden,1))
 def forward(self,b,members):
  x=graph_embedding(self,b);parts=[]
  assert sorted(j for g in members for j in g)==list(range(len(x)))
  for group in members:
   ids=torch.tensor(group,dtype=torch.long,device=x.device);h=x.index_select(0,ids)
   ctx=torch.cat((h,h.mean(0).expand_as(h),h.max(0).values.expand_as(h)),dim=1)
   parts.append((ids,self.head(ctx).squeeze(1)))
  out=x.new_zeros(len(x))
  for ids,values in parts:out=out.index_copy(0,ids,values)
  return out
def make_model(arch,input_width=None):
 if arch=='mlp':return nn.Sequential(nn.Linear(input_width,24),nn.Tanh(),nn.Linear(24,1))
 if arch=='v3context':return ContextGraph()
 if arch in ('v2','v3'):return graph_model.GraphModel(hidden=32,layers=3,dropout=.1)
 raise ValueError(arch)
def one_loss(scores,index,groups,objective):
 if objective=='log-group':return cost_regret_ranker.regret_loss(scores,index,groups,'log-regret')
 terms=[];totals=[];counts=[]
 for g in groups:
  assert g.split=='train' and g.pairs
  positive=torch.tensor([index[p.preferred]for p in g.pairs],dtype=torch.long)
  negative=torch.tensor([index[p.other]for p in g.pairs],dtype=torch.long)
  w=torch.tensor([abs(p.delta)for p in g.pairs],dtype=scores.dtype)
  a=(F.softplus(scores[negative]-scores[positive])*w).sum()
  terms.append(a/w.sum());totals.append(a);counts.append(w.sum())
 if objective=='abs-group':return torch.stack(terms).mean()
 if objective=='abs-batch':return torch.stack(totals).sum()/torch.stack(counts).sum()
 raise ValueError(objective)
def score(model,arch,data,groups,keys,mu,sd):
 i={k:j for j,k in enumerate(keys)}
 if arch=='mlp':
  x=np.clip((np.asarray([data['scalar'][k]for k in keys])-mu)/sd,-8,8)
  raw=model(torch.tensor(x,dtype=torch.float32)).squeeze(-1)
 else:
  graphs=data['graphs'] if arch=='v2' else data['graphs_v3']
  b=graph_model.collate([graphs[k]for k in keys])
  if arch=='v3context':raw=model(b,[[i[c.id]for c in g.children]for g in groups])
  else:raw=model(b)
 return base.group_scores(raw,keys,data['base']),i
def train(data,variant,seed,steps):
 arch,objective=VARIANTS[variant]
 groups=[g for g in data['groups']if g.pairs];assert groups and all(g.split=='train'for g in groups)
 keys=sorted({c.id for g in groups for c in g.children});assert set(keys)==set(data['graphs'])==set(data['graphs_v3'])
 torch.manual_seed(seed);random.seed(seed);torch.use_deterministic_algorithms(True)
 mu=sd=None;X=None
 if arch=='mlp':
  X=np.asarray([data['scalar'][k]for k in keys]);mu=X.mean(0);sd=X.std(0);sd[sd<1e-8]=1.
 model=make_model(arch,None if X is None else X.shape[1])
 if arch!='mlp':
  graphs=data['graphs']if arch=='v2'else data['graphs_v3']
  model.set_normalization(*graph_model.train_normalization([graphs[k]for k in keys]))
 optim=torch.optim.AdamW(model.parameters(),lr=LR,weight_decay=1e-4)
 model.train();digest=hashlib.sha256();n=epoch=exposures=0;history=[];t=time.perf_counter()
 while n<steps:
  for gs in sibling_ranker.frontier_batches(groups,data['graphs_v3'],MAX_GRAPHS,MAX_NODES,seed+epoch):
   if n>=steps:break
   kk=list(dict.fromkeys(c.id for g in gs for c in g.children))
   digest.update(json.dumps([g.id for g in gs],separators=(',',':')).encode()+b'\n')
   optim.zero_grad(set_to_none=True);s,i=score(model,arch,data,gs,kk,mu,sd)
   loss=one_loss(s,i,gs,objective);loss.backward();nn.utils.clip_grad_norm_(model.parameters(),5.);optim.step()
   n+=1;exposures+=len(gs)
   if n==1 or n%50==0:history.append([n,float(loss.detach())])
  epoch+=1
 saved={'encoding':ENCODING,'variant':variant,'arch':arch,'objective':objective,'seed':seed,'state_dict':model.state_dict(),
        'mean':None if mu is None else torch.tensor(mu,dtype=torch.float64),'std':None if sd is None else torch.tensor(sd,dtype=torch.float64)}
 counts=collections.Counter()
 for g in groups:counts[g.family]+=len(g.pairs)
 return saved,{'steps':n,'groupExposures':exposures,'groupBatchSha256':digest.hexdigest(),'epochsStarted':epoch,'history':history,
               'wallSeconds':time.perf_counter()-t,'parameters':sum(p.numel()for p in model.parameters()),'groups':len(groups),'pairs':sum(counts.values()),'pairsPerFamily':dict(counts)}
def rounded(x):return round(float(x),12)
def tie_only(groups,primary,learned):
 out={}
 for g in groups:
  keys=sorted(g.children,key=lambda c:(-rounded(primary[c.id]),-rounded(learned[c.id]),c.candidate))
  last=None;rank=0
  for i,c in enumerate(keys):
   val=(rounded(primary[c.id]),rounded(learned[c.id]))
   if val!=last:rank=len(keys)-i;last=val
   out[c.id]=rank
 return out
def metrics(groups,scores):
 out=base.metrics(groups,scores);stats=collections.defaultdict(collections.Counter)
 for g in groups:
  for p in g.pairs:
   a=rounded(scores.get(p.preferred,0.));b=rounded(scores.get(p.other,0.))
   q=1. if a>b else .5 if a==b else 0.
   w=abs(p.delta)
   for k in (p.kind,g.family+':'+p.kind):
    z=stats[k];z['pairs']+=1;z['wins']+=int(a>b);z['ties']+=int(a==b)
    z['absoluteWeight']+=w;z['absoluteWeightedCorrect']+=w*q
 out['byPairType']={k:dict(z)|{'absoluteWeightedConcordance':z['absoluteWeightedCorrect']/z['absoluteWeight']} for k,z in stats.items()}
 return out
def save_train(a):
 t=time.perf_counter();data=load(a.root,'train');prep=time.perf_counter()-t
 if a.out.exists():raise RuntimeError('fresh output directory required')
 a.out.mkdir(parents=True)
 saved,info=train(data,a.variant,a.seed,a.steps);dest=a.out/'ranker.pt';torch.save(saved,dest)
 meta={'encoding':ENCODING,'scope':'train only; no validation/test labels or fitting on holdout','variant':a.variant,'seed':a.seed,
       'steps':a.steps,'trainCohorts':list(TRAIN),'trainHashes':data['hashes'],'trainFamilies':sorted(data['families']),
       'trainIds':data['presentations'],'sourceHashes':source_hashes(),'torchVersion':str(torch.__version__),
       'modelSha256':base.sha(dest),'training':info,'graphPreprocessingSeconds':prep,
       'config':{'maxGraphs':MAX_GRAPHS,'maxNodes':MAX_NODES,'lr':LR,'tieDigits':12,'threads':a.threads,'objective':VARIANTS[a.variant][1],
                 'batchRule':'all variants graph-v3 node-budget; matched group order','absoluteBatchMeaning':'absolute regret weighting normalized over entire minibatch, not each group; not exact full-dataset global normalization',
                 'scientific':a.steps==STEPS}}
 (a.out/'TRAIN_PROTOCOL.json').write_text(json.dumps(meta,indent=2)+'\n')
 print(json.dumps({'variant':a.variant,'seed':a.seed,'training':info,'graphPreprocessingSeconds':prep},indent=2))
def val(a):
 m=json.loads((a.model/'TRAIN_PROTOCOL.json').read_text())
 assert m['encoding']==ENCODING and m['sourceHashes']==source_hashes() and m['torchVersion']==str(torch.__version__)
 assert m['trainCohorts']==list(TRAIN) and m['variant']in VARIANTS and m['seed']in SEEDS
 assert m['config']['tieDigits']==12 and m['config']['maxGraphs']==MAX_GRAPHS and m['config']['maxNodes']==MAX_NODES
 assert base.sha(a.model/'ranker.pt')==m['modelSha256']
 t=time.perf_counter();data=load(a.root,'validation');prep=time.perf_counter()-t
 assert set(m['trainFamilies']).isdisjoint(data['families']) and set(m['trainIds']).isdisjoint(data['presentations'])
 assert m['trainHashes'][0]['global']==data['hashes'][0]['global'] and m['trainHashes'][0]['pairAudit']==data['hashes'][0]['pairAudit']
 saved=torch.load(a.model/'ranker.pt',map_location='cpu',weights_only=True)
 assert saved['encoding']==ENCODING and saved['variant']==m['variant'] and saved['seed']==m['seed']
 arch,objective=VARIANTS[m['variant']];assert arch==saved['arch'] and objective==saved['objective']
 mu=None if saved['mean']is None else saved['mean'].numpy();sd=None if saved['std']is None else saved['std'].numpy()
 model=make_model(arch,None if mu is None else len(mu));model.load_state_dict(saved['state_dict']);model.eval()
 out={};start=time.perf_counter();groups=data['groups']
 with torch.no_grad():
  for gs in sibling_ranker.frontier_batches([g for g in groups if g.children],data['graphs_v3'],MAX_GRAPHS,MAX_NODES):
   kk=list(dict.fromkeys(c.id for g in gs for c in g.children));s,_=score(model,arch,data,gs,kk,mu,sd)
   assert not out.keys()&set(kk)
   out.update(zip(kk,s.tolist()))
 assert set(out)==set(data['graphs'])
 wall=time.perf_counter()-start
 report={'scope':'frozen validation-only, offline frontier proxy not dynamic recursive speed','protocolSha256':base.sha(a.model/'TRAIN_PROTOCOL.json'),
         'modelSha256':m['modelSha256'],'variant':m['variant'],'seed':m['seed'],'validationHashes':data['hashes'],
         'graphPreprocessingSeconds':prep,'inferenceSeconds':wall,'baselines':{k:metrics(groups,s)for k,s in (('grammar',{}),('symbolic',data['symbolic']),('pair',data['pair_symbolic']))},
         'residual':metrics(groups,out),'pairTieOnly':metrics(groups,tie_only(groups,data['pair_symbolic'],out))}
 if a.out.exists():raise RuntimeError('fresh report path required')
 a.out.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
def main():
 p=argparse.ArgumentParser();sub=p.add_subparsers(dest='cmd',required=True)
 t=sub.add_parser('train');t.add_argument('--root',type=Path,required=True);t.add_argument('--out',type=Path,required=True);t.add_argument('--variant',choices=VARIANTS,required=True);t.add_argument('--seed',type=int,choices=SEEDS,required=True);t.add_argument('--steps',type=int,default=STEPS,choices=(1,STEPS));t.add_argument('--threads',type=int,default=2)
 v=sub.add_parser('validate');v.add_argument('--root',type=Path,required=True);v.add_argument('--model',type=Path,required=True);v.add_argument('--out',type=Path,required=True);v.add_argument('--threads',type=int,default=2)
 a=p.parse_args();torch.set_num_threads(a.threads);torch.set_num_interop_threads(1)
 if a.cmd=='train':save_train(a)
 else:val(a)
if __name__=='__main__':main()
