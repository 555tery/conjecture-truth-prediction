"""Physically train/validation-only occurrence-local-v2 GNN/MLP ranking ablation."""
import argparse,collections,gzip,hashlib,json,math,random,time
from pathlib import Path
import numpy as np
import occurrence_graph
from post_gac_residual import post_gac_features
from cost_regret_ranker import CostChild,CostFrontier,pairs_from_children,_check_train_pair,regret_loss
from sibling_ranker import frontier_batches
TRAIN_NAMES=("train","train-extra-360","train-extra-720")
COHORTS=(30,60,120,480,1200)
SEEDS=(17,71,271)
ENCODING="occurrence-local-v2"
def sha(p):
 h=hashlib.sha256()
 with open(p,"rb")as f:
  for b in iter(lambda:f.read(1<<20),b""):h.update(b)
 return h.hexdigest()
def jsonl(p):
 with gzip.open(p,"rt")as f:
  for line in f:
   if line.strip():yield json.loads(line)
def bits(m):return [i for i in range(m.bit_length())if m>>i&1]
def gac(tables,dom):
 d=list(dom);changed=True
 while changed:
  changed=False
  for sc,rows in tables:
   good=[r for r in rows if all(d[i]>>v&1 for i,v in zip(sc,r))]
   if not good:return None
   for j,i in enumerate(sc):
    support=0
    for r in good:support|=1<<r[j]
    q=d[i]&support
    if not q:return None
    if q!=d[i]:d[i]=q;changed=True
 return tuple(d)
def allowed_dir(path,split):
 d=Path(path).resolve()
 if split=="train" and d.name not in TRAIN_NAMES:raise ValueError("only explicit predeclared train directories")
 if split=="validation" and d.name!="validation":raise ValueError("only validation directory")
 if split not in ("train","validation"):raise ValueError("test forbidden")
 return d
def load_fold(path,split):
 from graph_model import graph_from_record
 d=allowed_dir(path,split)
 pre=d/"LINEAR_PRELABEL.json";mp=d/"LINEAR_LABEL_MANIFEST.json";hp=d/"PRELABEL_HASHES.json"
 glob=d.parent/"PRELABEL_GLOBAL_AUDIT.json"
 M=json.loads(mp.read_text());P=json.loads(pre.read_text());H=json.loads(hp.read_text());A=json.loads(glob.read_text())
 encsha=sha(Path(occurrence_graph.__file__))
 assert M["split"]==P["split"]==H["split"]==split and M["cohort"]==P.get("cohort",P["split"])==H.get("cohort",H["split"])==d.name
 assert M["graphEncoding"]==A["graphEncoding"]==ENCODING
 assert M["graphEncodingSha256"]==A["graphEncodingSha256"]==encsha
 assert M["prelabelSha256"]==H["prelabelSha256"]==A["cohorts"][d.name]["prelabelSha256"]==sha(pre)
 assert A["cohorts"][d.name]["hashManifestSha256"]==sha(hp)
 assert A["familySplitDisjoint"] and A["constraintSignatureSplitDisjoint"]
 assert [x["id"]for x in P["presentations"]]==[x["id"]for x in M["presentations"]]
 paths={k:d/("linear-"+k+".jsonl.gz")for k in ("graphs","frontiers","costs","symbolic","pair-symbolic","train-regret")}
 for p in paths.values():assert M["files"][p.name]==sha(p)
 source={}
 for x in P["presentations"]:
  assert x["split"]==split
  source[x["id"]]=(x,[(tuple(t["scope"]),tuple(tuple(r)for r in t["allowedRows"]))for t in x["tables"]])
 costs={};symbolic={};pair_symbolic={}
 for r in jsonl(paths["costs"]):
  key=r["id"]
  assert key not in costs and r["split"]==split and r["presentation"]in source
  assert r["family"]==source[r["presentation"]][0]["family"]
  assert type(r["h"])is int and r["h"]in (0,1) and type(r["c"])is int and r["c"]>0
  assert r["survivesLocalFilter"] and r["c"]==r["expansions"]+r["childGacCalls"]
  assert (r["firstWitnessCost"],r["failedExhaustCost"])==((r["c"],None)if r["h"]else(None,r["c"]))
  costs[key]=r
 for name,out in (("symbolic",symbolic),("pair-symbolic",pair_symbolic)):
  for r in jsonl(paths[name]):
   assert r["id"]not in out and r["id"]in costs and math.isfinite(r["priority"])
   out[r["id"]]=r["priority"]
 assert set(symbolic)==set(pair_symbolic)==set(costs)
 groups=[];metadata={};seen=set();gids=set();expected_pairs={}
 for g in jsonl(paths["frontiers"]):
  gid=g["id"];pid=g["presentation"];assert gid not in gids and g["split"]==split and pid in source;gids.add(gid)
  sp,T=source[pid];ds=sp["domainSizes"];assert g["family"]==sp["family"] and g["completeSurvivorObserved"]
  root=gac(T,tuple((1<<v)-1 for v in ds));parent=g["parentDomains"]
  if parent is None:
   assert root is None and g.get("rootFiltered") and not g["children"];groups.append(CostFrontier(gid,pid,g["family"],g["broadGroup"],split,True,(),()));continue
  pp=tuple(tuple(x)for x in g["parentAssignments"]);parent=tuple(parent)
  rr=root
  for i,v in pp:
   assert rr is not None and rr[i]>>v&1
   rr=gac(T,rr[:i]+(1<<v,)+rr[i+1:])
  assert rr==parent
  i=g["nextSymbol"]
  if i is None:
   assert all(v.bit_count()==1 for v in parent) and not g["children"];groups.append(CostFrontier(gid,pid,g["family"],g["broadGroup"],split,True,(),()));continue
  assert i==next(j for j,v in enumerate(parent)if v.bit_count()>1)
  expected={}
  for v in bits(parent[i]):
   sub=gac(T,parent[:i]+(1<<v,)+parent[i+1:])
   if sub is not None:expected[v]=sub
  assert sorted(expected)==sorted(g["soundSurvivorDomain"])==sorted(x["candidate"]for x in g["children"])
  cs=[]
  for r in g["children"]:
   key=r["id"];v=r["candidate"];z=costs[key]
   assert key not in seen and z["presentation"]==pid;seen.add(key)
   assert r["h"]==r["label"]==z["h"]and r["c"]==z["c"]and r["survivesLocalFilter"]
   sub=tuple(r["propagatedDomains"]);part=tuple(tuple(x)for x in r["assignments"])
   assert sub==expected[v]and part==tuple(sorted((*pp,(i,v))))
   cs.append(CostChild(key,v,r["h"],r["c"]));metadata[key]=(pid,sub,part,parent)
  assert len({c.candidate for c in cs})==len(cs)
  pos=sum(c.h for c in cs);neg=len(cs)-pos
  assert (g["observedPositiveSurvivors"],g["observedNegativeSurvivors"],g["positiveNegativePairs"])==(pos,neg,pos*neg)
  cs=tuple(sorted(cs,key=lambda x:x.candidate));pairs=pairs_from_children(cs)
  group=CostFrontier(gid,pid,g["family"],g["broadGroup"],split,True,cs,pairs)
  groups.append(group)
  if split=="train":
   for p in pairs:expected_pairs[(gid,p.left,p.right)]=(group,p)
 assert seen==set(costs)
 checked={}
 for r in jsonl(paths["train-regret"]):
  key=(r["frontierId"],r["leftId"],r["rightId"])
  assert split=="train" and key in expected_pairs and key not in checked
  group,p=expected_pairs[key];checked[key]=_check_train_pair(r,group,p)
 assert set(checked)==set(expected_pairs)
 retained={c.id for g in groups if split=="validation" or g.pairs for c in g.children}
 graphs={};scalar={};base={};graph_seen=set()
 for r in jsonl(paths["graphs"]):
  key=r["id"]
  assert key not in graph_seen;graph_seen.add(key)
  assert key in costs and r["label"]==costs[key]["h"]and r["family"]==costs[key]["family"]and r["split"]==split
  if key not in retained:continue
  assert key not in graphs
  pid,sub,part,parent=metadata[key];sp,T=source[pid];ds=sp["domainSizes"]
  fractions=[sum(all(sub[i]>>v&1 for i,v in zip(sc,row))for row in rows)/math.prod(sub[i].bit_count()for i in sc)for sc,rows in T]
  rebuilt=occurrence_graph.graph(ds,T,part,sub,fractions)
  assert rebuilt["nodes"]==r["nodes"]and rebuilt["edges"]==r["edges"]
  inp={k:r[k]for k in ("id","family","split","nodes","edges")}
  graphs[key]=graph_from_record(inp,allow_unlabeled=True)
  ft,score=post_gac_features(sub,T,parent,[i for i,v in part]);assert abs(score-symbolic[key])<1e-10
  scalar[key]=ft
 assert graph_seen==set(costs) and set(graphs)==retained and all(g.label is None for g in graphs.values())
 for g in groups:
  if not g.children:continue
  b=np.asarray([symbolic[c.id]for c in g.children]);z=(b-b.mean())/max(.25,float(b.std()))
  for j,c in enumerate(g.children):
   if c.id in retained:scalar[c.id]=np.r_[scalar[c.id],z[j],len(g.children)];base[c.id]=z[j]
 return {"groups":groups,"graphs":graphs,"scalar":scalar,"base":base,"symbolic":symbolic,"pair_symbolic":pair_symbolic,
   "presentations":[x["id"]for x in P["presentations"]],"families":set(x["family"]for x in P["presentations"]),
   "hashes":{"prelabel":sha(pre),"manifest":sha(mp),"global":sha(glob),"encoding":encsha}}

def merge(folds):
 groups=[];present=[];out={k:{}for k in ("graphs","scalar","base","symbolic","pair_symbolic")}
 for f in folds:
  assert not set(present)&set(f["presentations"]);present+=f["presentations"];groups+=f["groups"]
  for k in out:
   assert not out[k].keys()&f[k].keys();out[k].update(f[k])
 return dict(out,groups=groups,presentations=present,families=set.union(*(f["families"]for f in folds)),hashes=[f["hashes"]for f in folds])
def cohort(data,n):
 ids=set(data["presentations"][:n]);assert len(ids)==n
 groups=[g for g in data["groups"]if g.presentation in ids and g.pairs]
 selected={c.id for g in groups for c in g.children}
 return groups,{k:{i:data[k][i]for i in selected}for k in ("graphs","scalar","base")}
def group_scores(raw,keys,base):
 import torch
 return torch.tanh(raw)+torch.tensor([base[k]for k in keys],dtype=raw.dtype,device=raw.device)
def fit(groups,data,arch,seed,steps,max_graphs,max_nodes,lr):
 import torch
 from torch import nn
 from graph_model import GraphModel,collate,train_normalization
 torch.manual_seed(seed);random.seed(seed);torch.use_deterministic_algorithms(True)
 graphs=data["graphs"];sc=data["scalar"];base=data["base"];keys=sorted(graphs)
 if arch=="gnn":
  model=GraphModel(hidden=32,layers=3,dropout=.1)
  model.set_normalization(*train_normalization([graphs[k]for k in keys]))
  mu=sd=None
 else:
  X=np.asarray([sc[k]for k in keys]);mu=X.mean(0);sd=X.std(0);sd[sd<1e-8]=1.
  model=nn.Sequential(nn.Linear(X.shape[1],24),nn.Tanh(),nn.Linear(24,1))
 optimizer=torch.optim.AdamW(model.parameters(),lr=lr,weight_decay=1e-4)
 model.train();history=[];digest=hashlib.sha256();exposures=0;nstep=0;epoch=0;start=time.perf_counter()
 while nstep<steps:
  for gs in frontier_batches(groups,graphs,max_graphs,max_nodes,seed+epoch):
   if nstep>=steps:break
   kk=list(dict.fromkeys(c.id for g in gs for c in g.children));index={i:k for k,i in enumerate(kk)}
   digest.update(json.dumps([g.id for g in gs],separators=(",",":")).encode()+b"\n")
   optimizer.zero_grad(set_to_none=True)
   if arch=="gnn":raw=model(collate([graphs[k]for k in kk]))
   else:
    x=np.clip((np.asarray([sc[k]for k in kk])-mu)/sd,-8,8)
    raw=model(torch.tensor(x,dtype=torch.float32)).squeeze(-1)
   scores=group_scores(raw,kk,base);loss=regret_loss(scores,index,gs,"log-regret")
   loss.backward();nn.utils.clip_grad_norm_(model.parameters(),5.);optimizer.step()
   nstep+=1;exposures+=len(gs)
   if nstep==1 or nstep%50==0:history.append([nstep,float(loss.detach())])
  epoch+=1
 saved={"version":"linear-occurrence-v2-ranker-v1","arch":arch,"state_dict":model.state_dict(),
   "config":model.config if arch=="gnn"else {"input":len(mu),"hidden":24},
   "mean":None if mu is None else torch.tensor(mu,dtype=torch.float64),
   "std":None if sd is None else torch.tensor(sd,dtype=torch.float64)}
 return saved,{"steps":nstep,"groupExposures":exposures,"groupBatchSha256":digest.hexdigest(),"epochsStarted":epoch,
   "history":history,"wallSeconds":time.perf_counter()-start,"normalization":"unique informative train graph states only"}
def predict(saved,data,max_graphs,max_nodes):
 import torch
 from torch import nn
 from graph_model import GraphModel,collate,batches
 arch=saved["arch"];graphs=data["graphs"];sc=data["scalar"];base=data["base"]
 if arch=="gnn":model=GraphModel(**saved["config"])
 else:model=nn.Sequential(nn.Linear(saved["config"]["input"],24),nn.Tanh(),nn.Linear(24,1))
 model.load_state_dict(saved["state_dict"]);model.eval()
 out={};start=time.perf_counter()
 with torch.no_grad():
  for batch in batches(list(graphs.values()),max_graphs,max_nodes):
   kk=[g.id for g in batch]
   if arch=="gnn":raw=model(collate(batch))
   else:
    mu=saved["mean"].numpy();sd=saved["std"].numpy();x=np.clip((np.asarray([sc[k]for k in kk])-mu)/sd,-8,8)
    raw=model(torch.tensor(x,dtype=torch.float32)).squeeze(-1)
   scores=group_scores(raw,kk,base).tolist();out.update(zip(kk,scores))
 return out,time.perf_counter()-start
def metrics(groups,scores):
 d=collections.Counter();weighted=0.;ww=0.;macro=0.;mixed=0
 for g in groups:
  order=sorted(g.children,key=lambda c:(-round(float(scores.get(c.id,0.)),12),c.candidate));work=0
  for c in order:
   work+=c.c
   if c.h:break
  oracle=min((c.c for c in g.children if c.h),default=sum(c.c for c in g.children))
  d["groups"]+=1;d["work"]+=work;d["oracle"]+=oracle
  if any(c.h for c in g.children):d["positiveWork"]+=work;d["positiveGroups"]+=1
  if g.pairs:
   qw=0.;sw=0.
   for p in g.pairs:
    w=math.log1p(abs(p.delta));a=round(float(scores.get(p.preferred,0.)),12);b=round(float(scores.get(p.other,0.)),12);q=1. if a>b else .5 if a==b else 0.
    qw+=w*q;sw+=w
   weighted+=qw;ww+=sw;macro+=qw/sw;mixed+=1
 return dict(d)|{"regret":d["work"]-d["oracle"],"informativeGroups":mixed,
   "weightedConcordance":weighted/ww if ww else None,"macroWeightedConcordance":macro/mixed if mixed else None}
def train_main(a):
 import torch
 dirs=[allowed_dir(d,"train")for d in a.train_dirs]
 assert tuple(d.name for d in dirs)==TRAIN_NAMES[:len(dirs)] and len({d.parent for d in dirs})==1
 data=merge([load_fold(d,"train")for d in dirs]);assert all(g.split=="train"for g in data["groups"])
 torch.set_num_threads(a.threads);torch.set_num_interop_threads(1)
 out=a.out;out.mkdir(parents=True,exist_ok=True)
 if (out/"GNN_CURVE_PROTOCOL.json").exists():raise RuntimeError("refuse overwrite existing model protocol")
 import graph_model,cost_regret_ranker,sibling_ranker,post_gac_residual
 protocol={"scope":"physically train-only fixed cohorts, no validation/test access","encoding":ENCODING,"sourceHashes":{Path(m.__file__).name:sha(Path(m.__file__))for m in (graph_model,cost_regret_ranker,sibling_ranker,post_gac_residual,occurrence_graph)}|{Path(__file__).name:sha(Path(__file__))},"torchVersion":torch.__version__,
  "encodingSha256":sha(Path(occurrence_graph.__file__)),"trainHashes":data["hashes"],
  "trainFamilies":sorted(data["families"]),"trainPresentationIds":data["presentations"],
  "cohortSizes":list(COHORTS),"steps":a.steps,"seeds":list(SEEDS),"tieRoundDigits":12,
  "objective":"per-group normalized log1p absolute branch-regret weighted pair logistic",
  "architectures":["gnn-residual","mlp-residual"],"optimizer":"shared AdamW, fixed updates and matched group-batch order",
  "maxGraphs":a.max_graphs,"maxNodes":a.max_nodes,"lr":a.lr,"models":[],"missing":[]}
 for n in COHORTS:
  if n>len(data["presentations"]):protocol["missing"].append(n);continue
  gs,z=cohort(data,n);assert gs and all(g.split=="train"for g in gs)
  for seed in SEEDS:
   controls=[]
   for arch in ("mlp","gnn"):
    saved,info=fit(gs,z,arch,seed,a.steps,a.max_graphs,a.max_nodes,a.lr)
    dest=out/(str(n)+"-"+arch+"-"+str(seed)+".pt");torch.save(saved,dest)
    controls.append(info["groupBatchSha256"])
    protocol["models"].append({"cohort":n,"arch":arch,"seed":seed,"file":dest.name,"sha256":sha(dest),
      "trainGroups":len(gs),"trainPairs":sum(len(g.pairs)for g in gs),"trainGraphs":len(z["graphs"]),"training":info})
   assert controls[0]==controls[1]
 (out/"GNN_CURVE_PROTOCOL.json").write_text(json.dumps(protocol,indent=2)+"\n")
def validate_main(a):
 import torch
 protocol=json.loads((a.models/"GNN_CURVE_PROTOCOL.json").read_text())
 assert protocol["encoding"]==ENCODING and protocol["encodingSha256"]==sha(Path(occurrence_graph.__file__))
 import graph_model,cost_regret_ranker,sibling_ranker,post_gac_residual
 actual={Path(m.__file__).name:sha(Path(m.__file__))for m in (graph_model,cost_regret_ranker,sibling_ranker,post_gac_residual,occurrence_graph)}|{Path(__file__).name:sha(Path(__file__))}
 assert actual==protocol["sourceHashes"] and torch.__version__==protocol["torchVersion"]
 d=allowed_dir(a.validation,"validation");val=load_fold(d,"validation")
 assert set(protocol["trainFamilies"]).isdisjoint(val["families"])
 assert set(protocol["trainPresentationIds"]).isdisjoint(val["presentations"])
 assert protocol["trainHashes"][0]["global"]==val["hashes"]["global"]
 torch.set_num_threads(a.threads);torch.set_num_interop_threads(1)
 data=val;groups=val["groups"];out={"scope":"validation-only frozen inference; no fitting or test access","protocolSha256":sha(a.models/"GNN_CURVE_PROTOCOL.json"),"validationHashes":val["hashes"],
   "baselines":{"grammar":metrics(groups,{}),"symbolic":metrics(groups,val["symbolic"]),"pair":metrics(groups,val["pair_symbolic"])},"models":[]}
 for rec in protocol["models"]:
  p=a.models/rec["file"];assert sha(p)==rec["sha256"]
  saved=torch.load(p,map_location="cpu",weights_only=True);assert saved["version"]=="linear-occurrence-v2-ranker-v1" and saved["arch"]==rec["arch"]
  scores,wall=predict(saved,data,protocol["maxGraphs"],protocol["maxNodes"])
  out["models"].append({**{k:rec[k]for k in ("cohort","arch","seed","sha256")},"metrics":metrics(groups,scores),"inferenceSeconds":wall})
 a.out.write_text(json.dumps(out,indent=2)+"\n")
def main():
 p=argparse.ArgumentParser();sub=p.add_subparsers(dest="cmd",required=True)
 t=sub.add_parser("train");t.add_argument("--train-dirs",type=Path,nargs="+",required=True);t.add_argument("--out",type=Path,required=True)
 t.add_argument("--steps",type=int,default=400);t.add_argument("--max-graphs",type=int,default=16);t.add_argument("--max-nodes",type=int,default=16000);t.add_argument("--lr",type=float,default=.001);t.add_argument("--threads",type=int,default=2)
 e=sub.add_parser("validate");e.add_argument("--validation",type=Path,required=True);e.add_argument("--models",type=Path,required=True);e.add_argument("--out",type=Path,required=True);e.add_argument("--threads",type=int,default=2)
 a=p.parse_args()
 if a.cmd=="train":train_main(a)
 else:validate_main(a)
if __name__=="__main__":main()
