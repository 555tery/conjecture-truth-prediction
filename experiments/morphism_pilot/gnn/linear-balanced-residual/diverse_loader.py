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
def allowed_dir(path,split,train_names=TRAIN_NAMES,val_names=('validation',)):
 d=Path(path).resolve()
 if split=="train" and d.name not in train_names:raise ValueError("only explicit predeclared train directories")
 if split=="validation" and d.name not in val_names:raise ValueError("only validation directory")
 if split not in ("train","validation"):raise ValueError("test forbidden")
 return d
def load_fold(path,split,train_names=TRAIN_NAMES,val_names=('validation',),pair_encoder=None):
 from graph_model import graph_from_record
 d=allowed_dir(path,split,train_names,val_names)
 pre=d/"LINEAR_PRELABEL.json";mp=d/"LINEAR_LABEL_MANIFEST.json";hp=d/"PRELABEL_HASHES.json"
 glob=d.parent/"PRELABEL_GLOBAL_AUDIT.json"
 M=json.loads(mp.read_text());P=json.loads(pre.read_text());H=json.loads(hp.read_text());A=json.loads(glob.read_text())
 encsha=sha(Path(occurrence_graph.__file__))
 assert M["split"]==P["split"]==H["split"]==split and M["cohort"]==P.get("cohort",P["split"])==H.get("cohort",H["split"])==d.name
 assert M["graphEncoding"]==A["graphEncoding"]==ENCODING
 assert M["graphEncodingSha256"]==A["graphEncodingSha256"]==encsha
 assert M["prelabelSha256"]==H["prelabelSha256"]==A["cohorts"][d.name]["prelabelSha256"]==sha(pre)
 assert A["cohorts"][d.name]["hashManifestSha256"]==sha(hp)
 assert A['familySplitDisjoint']
 if pair_encoder is None:assert A['constraintSignatureSplitDisjoint']
 else:
  assert A['version']=='physical-diverse-finite-csp-v1' and A['oldLabelsRead'] is False and A['oldFingerprintOverlap']==0
  v3audit=d.parent/'V3_PRELABEL_ALIAS_COUNT_AUDIT.json';V=json.loads(v3audit.read_text())
  assert V['pass'] and V['prelabelAuditSha256']==sha(glob) and V['baseEncoderSha256']==encsha
  assert V['encoderSha256']==sha(Path(pair_encoder.__file__))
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
 graphs={};graphs_v3={};scalar={};base={};graph_seen=set()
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
  if pair_encoder is not None:
   x=pair_encoder.graph(ds,T,part,sub,fractions)
   graphs_v3[key]=graph_from_record({k:inp[k]for k in ('id','family','split')}|x,allow_unlabeled=True)
  ft,score=post_gac_features(sub,T,parent,[i for i,v in part]);assert abs(score-symbolic[key])<1e-10
  scalar[key]=ft
 assert graph_seen==set(costs) and set(graphs)==retained and all(g.label is None for g in graphs.values())
 for g in groups:
  if not g.children:continue
  b=np.asarray([symbolic[c.id]for c in g.children]);z=(b-b.mean())/max(.25,float(b.std()))
  for j,c in enumerate(g.children):
   if c.id in retained:scalar[c.id]=np.r_[scalar[c.id],z[j],len(g.children)];base[c.id]=z[j]
 if pair_encoder is not None:assert set(graphs_v3)==retained and all(g.label is None for g in graphs_v3.values())
 return {"groups":groups,"graphs":graphs,"graphs_v3":graphs_v3,"scalar":scalar,"base":base,"symbolic":symbolic,"pair_symbolic":pair_symbolic,
   "presentations":[x["id"]for x in P["presentations"]],"families":set(x["family"]for x in P["presentations"]),
   "hashes":{"prelabel":sha(pre),"manifest":sha(mp),"global":sha(glob),"encoding":encsha,**({"pairEncoding":V["encoderSha256"],"pairAudit":sha(v3audit)}if pair_encoder is not None else {})}}

def merge(folds):
 groups=[];present=[];out={k:{}for k in ("graphs","scalar","base","symbolic","pair_symbolic")}
 for f in folds:
  assert not set(present)&set(f["presentations"]);present+=f["presentations"];groups+=f["groups"]
  for k in out:
   assert not out[k].keys()&f[k].keys();out[k].update(f[k])
 return dict(out,groups=groups,presentations=present,families=set.union(*(f["families"]for f in folds)),hashes=[f["hashes"]for f in folds])

def group_scores(raw,keys,base):
 import torch
 return torch.tanh(raw)+torch.tensor([base[k]for k in keys],dtype=raw.dtype,device=raw.device)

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
