import argparse,collections,functools,gzip,hashlib,io,itertools,json,math,time,zipfile
from pathlib import Path
import numpy as np
import torch
import diverse_gnn_adapter as model_api
import occurrence_graph,occurrence_pair_graph,graph_model,post_gac_residual
from cost_regret_ranker import CostChild,CostFrontier,pairs_from_children
TEST=('test-a','test-b')
TRAIN=model_api.TRAIN
LOCK_COMMIT='21a3c9a82cd884ba1b463059bca2236c69d3bca2'
VALIDATION_COMMIT='ff2dcd442b3cce6ddfb663cc2f593f4703e6a051'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def rows(p):
 with gzip.open(p,'rt')as f:
  for line in f:
   if line.strip():yield json.loads(line)
def put(p,d):
 assert not p.exists()
 p.write_text(json.dumps(d,indent=2)+'\n')
def verify_models(archive_dir,lock_dir):
 lp=lock_dir/'FROZEN_MODEL_ARCHIVES.json';vp=lock_dir/'FROZEN_VALIDATION_RESULTS.json'
 assert sha(lp)=='24bd44446d2c8a3991584ad25c95c0a835456ae2a0e39b6de6add4ed1efa938c'
 assert sha(vp)=='57ee3a85358d113515f39bb68c3200c35d74eee5f1da7bd9e90df193ce1c4bc0'
 L=read(lp);V=read(vp)
 assert L['run']==V['run']==51775004965 and L['trainingCommit']=='09778a885b05b0214856b31df7a94a1f0e20b7ff'
 assert L['archiveFields']==['name','id','archiveSha256'] and len(L['archives'])==len(V['rows'])==21
 assert V['rowFields']==['variant','seed','modelSha256','protocolSha256','inferenceSeconds','residual','pairTieOnly'] and V['completedJobs']==22
 expected={(v,s)for v in model_api.VARIANTS for s in model_api.SEEDS}
 vals={(r[0],r[1]):r for r in V['rows']};assert set(vals)==expected
 known=model_api.source_hashes();seen=set();p0=None;allmodels=[];proof=[]
 for name,aid,h in L['archives']:
  path=archive_dir/(name+'.zip');raw=path.read_bytes();assert digest(raw)==h
  with zipfile.ZipFile(io.BytesIO(raw))as z:
   assert set(z.namelist())=={'TRAIN_PROTOCOL.json','ranker.pt'} and len(z.namelist())==2
   pp=z.read('TRAIN_PROTOCOL.json');weights=z.read('ranker.pt');p=json.loads(pp)
  k=(p['variant'],p['seed']);assert k in expected and k not in seen;seen.add(k)
  assert name=='diverse-model-'+p['variant']+'-'+str(p['seed'])
  assert digest(pp)==vals[k][3] and digest(weights)==vals[k][2]==p['modelSha256']
  assert p['sourceHashes']==known and str(torch.__version__)==str(p['torchVersion'])
  assert p['encoding']==model_api.ENCODING and p['steps']==p['training']['steps']==400 and p['config']['scientific'] is True
  assert p['scope']=='train only; no validation/test labels or fitting on holdout'
  assert p['trainCohorts']==list(TRAIN) and len(p['trainIds'])==len(set(p['trainIds']))==240
  assert p['training']['groupBatchSha256']==V['batchHash400'][str(p['seed'])]
  assert p['config']['maxGraphs']==model_api.MAX_GRAPHS and p['config']['maxNodes']==model_api.MAX_NODES and p['config']['tieDigits']==12
  if p0 is None:p0=p
  else:
   assert p['trainHashes']==p0['trainHashes'] and p['trainIds']==p0['trainIds'] and p['trainFamilies']==p0['trainFamilies']
  proof.append({'name':name,'id':aid,'archiveSha256':h,'protocolSha256':digest(pp),'modelSha256':digest(weights)})
  allmodels.append((p,weights))
 assert seen==expected
 return L,V,allmodels,{'lockCommit':LOCK_COMMIT,'validationCommit':VALIDATION_COMMIT,'lockSha256':sha(lp),'validationSha256':sha(vp),
  'modelCount':len(proof),'archiveChecks':proof,'sourceHashes':known,'trainGlobal':p0['trainHashes'][0]['global'],'pairAudit':p0['trainHashes'][0]['pairAudit']}
def check_prelabel(root,L,proof,unlabeled):
 A=read(root/'PRELABEL_GLOBAL_AUDIT.json');V=read(root/'V3_PRELABEL_ALIAS_COUNT_AUDIT.json')
 assert sha(root/'PRELABEL_GLOBAL_AUDIT.json')==proof['trainGlobal']==V['prelabelAuditSha256']
 assert sha(root/'V3_PRELABEL_ALIAS_COUNT_AUDIT.json')==proof['pairAudit'] and V['pass']
 assert A['familySplitDisjoint'] and A['oldLabelsRead'] is False and A['oldFingerprintOverlap']==0
 result={}
 for n,expected in zip(TEST,L['testPrelabel']):
  d=root/n;pp=d/'LINEAR_PRELABEL.json';hp=d/'PRELABEL_HASHES.json';P=read(pp);H=read(hp);C=A['cohorts'][n]
  assert P['cohort']==H['cohort']==n and P['split']==H['split']==C['split']=='test'
  assert expected==sha(pp)==H['prelabelSha256']==C['prelabelSha256'] and sha(hp)==C['hashManifestSha256']
  assert len(P['presentations'])==len(H['fingerprints'])==32 and all(x['split']=='test'for x in P['presentations'])
  if unlabeled:assert not (d/'LINEAR_LABEL_MANIFEST.json').exists()
  result[n]={'prelabel':sha(pp),'ledger':sha(hp)}
 return result
def bits(m):return tuple(i for i in range(m.bit_length())if m>>i&1)
def as_sets(d):return tuple(frozenset(bits(x))for x in d)
def as_masks(d):return tuple(sum(1<<v for v in x)for x in d)
def independent(T):
 allowed=[(sc,set(R))for sc,R in T]
 @functools.cache
 def gac(dom):
  d=list(dom);probes=0;changed=True
  while changed:
   changed=False
   for sc,R in T:
    probes+=1;good=[r for r in R if all(v in d[i]for i,v in zip(sc,r))]
    if not good:return None,probes
    for j,i in enumerate(sc):
     q=d[i]&frozenset(r[j]for r in good)
     if not q:return None,probes
     if q!=d[i]:d[i]=q;changed=True
  return tuple(d),probes
 def children(d,i):return [gac(d[:i]+(frozenset([v]),)+d[i+1:])for v in sorted(d[i])]
 def leaf(d):
  w=tuple(next(iter(v))for v in d)
  assert all(tuple(w[i]for i in sc)in R for sc,R in allowed)
 @functools.cache
 def dfs(d):
  i=next((i for i,x in enumerate(d)if len(x)>1),None)
  if i is None:leaf(d);return 1,1,0,0
  ch=children(d,i);e=1;c=len(ch);p=sum(v for _,v in ch)
  for q,_ in ch:
   if q is None:continue
   h,e0,c0,p0=dfs(q);e+=e0;c+=c0;p+=p0
   if h:return 1,e,c,p
  return 0,e,c,p
 @functools.cache
 def count(d):
  i=next((i for i,x in enumerate(d)if len(x)>1),None)
  if i is None:leaf(d);return 1
  return sum(count(q)for q,_ in children(d,i)if q is not None)
 return gac,dfs,count
def local_scores(T,domain):
 good=[];fractions=[]
 for sc,R in T:
  rows=[r for r in R if all(v in domain[i]for i,v in zip(sc,r))]
  den=math.prod(len(domain[i])for i in sc);assert rows
  p=len(rows)/den;fractions.append(p)
  if p!=1:good.append((sc,rows,math.log(p)))
 scalar=sum(math.log(q)for q in fractions);corr=0.;zero=False
 for (si,vi,li),(sj,vj,lj) in itertools.combinations(good,2):
  shared=tuple(sorted(i for i in set(si)&set(sj)if len(domain[i])>1))
  if not shared:continue
  a=collections.Counter(tuple(r[si.index(i)]for i in shared)for r in vi)
  b=collections.Counter(tuple(r[sj.index(i)]for i in shared)for r in vj)
  joint=sum(a[k]*b[k]for k in a.keys()&b.keys());den=math.prod(len(domain[i])for i in set(si)|set(sj));assert joint<=den
  if joint==0:zero=True
  else:corr+=math.log(joint/den)-li-lj
 return fractions,scalar,-1e9 if zero else scalar+corr
def load_test(root,n,preproof):
 assert n in TEST;d=root/n;P=read(d/'LINEAR_PRELABEL.json');M=read(d/'LINEAR_LABEL_MANIFEST.json')
 assert M['split']==P['split']=='test' and M['cohort']==P['cohort']==n and M['depth']==2
 assert M['prelabelSha256']==preproof[n]['prelabel']==sha(d/'LINEAR_PRELABEL.json')
 assert M['graphEncoding']=='occurrence-local-v2' and M['graphEncodingSha256']==sha(occurrence_graph.__file__)
 filenames={k:d/('linear-'+k+'.jsonl.gz')for k in ('graphs','frontiers','costs','symbolic','pair-symbolic','train-regret')}
 for p in filenames.values():assert M['files'][p.name]==sha(p)
 assert not list(rows(filenames['train-regret']))
 specs={x['id']:x for x in P['presentations']};assert len(specs)==32 and len(M['presentations'])==32
 audit={};metadata={};expected_parents=set();observed_parents=set()
 for s in M['presentations']:
  pid=s['id'];assert pid in specs and pid not in audit and all(s[k]==v for k,v in specs[pid].items())
  T=tuple((tuple(x['scope']),tuple(map(tuple,x['allowedRows'])))for x in s['tables']);ds=tuple(s['domainSizes']);gac,dfs,count=independent(T)
  initial=tuple(frozenset(range(k))for k in ds);r,_=gac(initial)
  assert (0 if r is None else count(r))==s['fullSolutions']
  count.cache_clear()
  audit[pid]=(ds,T,gac,dfs,r,s['fullSolutions'])
  def walk(d,pp,depth):
   i=None if d is None else next((j for j,q in enumerate(d)if len(q)>1),None)
   key=(pid,pp,i);assert key not in expected_parents;expected_parents.add(key)
   if d is None or i is None or depth>=2:return
   for v in sorted(d[i]):
    z,_=gac(d[:i]+(frozenset([v]),)+d[i+1:])
    if z is not None:walk(z,tuple(sorted((*pp,(i,v)))),depth+1)
  walk(r,(),0)
 costs={}
 for c in rows(filenames['costs']):
  key=c['id'];assert key not in costs and c['split']=='test' and c['presentation']in specs
  assert c['family']==specs[c['presentation']]['family'] and c['survivesLocalFilter'] and c['h']in (0,1)
  assert c['c']==c['expansions']+c['childGacCalls'] and c['c']>0
  assert (c['firstWitnessCost'],c['failedExhaustCost'])==((c['c'],None)if c['h']else(None,c['c']))
  costs[key]=c
 scalarpri={};pairpri={}
 for field,out in (('symbolic',scalarpri),('pair-symbolic',pairpri)):
  for r in rows(filenames[field]):
   assert r['id']in costs and r['id']not in out and math.isfinite(r['priority'])
   out[r['id']]=r['priority']
 assert set(costs)==set(scalarpri)==set(pairpri)
 groups=[];seen=set();gids=set();stat=collections.Counter()
 for f in rows(filenames['frontiers']):
  pid=f['presentation'];gid=f['id'];assert f['split']=='test' and pid in audit and gid not in gids and f['completeSurvivorObserved'];gids.add(gid)
  ds,T,gac,dfs,rootdom,_=audit[pid];assert f['family']==specs[pid]['family']
  part=tuple(tuple(x)for x in f['parentAssignments']);key=(pid,part,f['nextSymbol']);assert key not in observed_parents;observed_parents.add(key)
  parent=f['parentDomains'];r=rootdom
  for i,v in part:
   assert r is not None and v in r[i];r,_=gac(r[:i]+(frozenset([v]),)+r[i+1:])
  if parent is None:
   assert r is None and f['rootFiltered'] and not f['children'];groups.append(CostFrontier(gid,pid,f['family'],f['broadGroup'],'test',True,(),()));continue
  assert as_masks(r)==tuple(parent);i=f['nextSymbol']
  if i is None:
   assert all(len(q)==1 for q in r) and not f['children'];groups.append(CostFrontier(gid,pid,f['family'],f['broadGroup'],'test',True,(),()));continue
  assert i==next(j for j,q in enumerate(r)if len(q)>1);expected={}
  for v in sorted(r[i]):
   sub,_=gac(r[:i]+(frozenset([v]),)+r[i+1:]);stat['candidateGacChecks']+=1
   if sub is not None:expected[v]=sub
  assert sorted(expected)==sorted(f['soundSurvivorDomain'])==sorted(x['candidate']for x in f['children'])
  cs=[]
  for ch in f['children']:
   key=ch['id'];v=ch['candidate'];z=costs[key];sub=expected[v];assert key not in seen and z['presentation']==pid;seen.add(key)
   q=as_masks(sub);pp=tuple(sorted((*part,(i,v))));assert q==tuple(ch['propagatedDomains']) and pp==tuple(tuple(x)for x in ch['assignments'])
   h,e,c,t=dfs(sub)
   assert (h,e,c,t)==(z['h'],z['expansions'],z['childGacCalls'],z['childLocalTableProbes'])
   assert ch['h']==ch['label']==h and ch['c']==z['c']==e+c and ch['survivesLocalFilter']
   F,scalar,pair=local_scores(T,sub);assert abs(scalar-scalarpri[key])<1e-10 and abs(pair-pairpri[key])<1e-10
   cs.append(CostChild(key,v,h,z['c']));metadata[key]=(ds,T,pp,q,tuple(parent),F)
   stat['verifiedStates']+=1
  cs=tuple(sorted(cs,key=lambda x:x.candidate));pos=sum(c.h for c in cs);neg=len(cs)-pos
  assert (f['observedPositiveSurvivors'],f['observedNegativeSurvivors'],f['positiveNegativePairs'])==(pos,neg,pos*neg)
  groups.append(CostFrontier(gid,pid,f['family'],f['broadGroup'],'test',True,cs,pairs_from_children(cs)))
 assert observed_parents==expected_parents and seen==set(costs)
 graphs={};graphs_v3={};scalar={};base={}
 for r in rows(filenames['graphs']):
  k=r['id'];assert k in metadata and k not in graphs and r['split']=='test' and r['label']==costs[k]['h'] and r['family']==costs[k]['family']
  ds,T,pp,q,parent,F=metadata[k];graph=occurrence_graph.graph(ds,T,pp,q,F);assert graph['nodes']==r['nodes'] and graph['edges']==r['edges']
  inp={j:r[j]for j in ('id','family','split')}
  graphs[k]=graph_model.graph_from_record(inp|graph,allow_unlabeled=True)
  graphs_v3[k]=graph_model.graph_from_record(inp|occurrence_pair_graph.graph(ds,T,pp,q,F),allow_unlabeled=True)
  ft,s=post_gac_residual.post_gac_features(q,T,parent,[i for i,v in pp]);assert abs(s-scalarpri[k])<1e-10;scalar[k]=ft
 assert set(graphs)==set(graphs_v3)==seen and all(g.label is None for g in (*graphs.values(),*graphs_v3.values()))
 for g in groups:
  if not g.children:continue
  b=np.asarray([scalarpri[c.id]for c in g.children]);z=(b-b.mean())/max(.25,float(b.std()))
  for j,c in enumerate(g.children):base[c.id]=z[j];scalar[c.id]=np.r_[scalar[c.id],z[j],len(g.children)]
 for _,_,gac,dfs,_,_ in audit.values():gac.cache_clear();dfs.cache_clear()
 return {'groups':groups,'graphs':graphs,'graphs_v3':graphs_v3,'scalar':scalar,'base':base,'symbolic':scalarpri,'pair_symbolic':pairpri,
  'presentations':list(specs),'families':set(x['family']for x in specs.values()),'hashes':{'prelabel':M['prelabelSha256'],'manifest':sha(d/'LINEAR_LABEL_MANIFEST.json')},
  'audit':dict(stat)|{'presentations':len(specs),'independentSetGacDfsCount':True,'noFurtherSelection':True}}
def restore(p,weights):
 saved=torch.load(io.BytesIO(weights),map_location='cpu',weights_only=True)
 variant=p['variant'];arch,obj=model_api.VARIANTS[variant]
 assert saved['encoding']==model_api.ENCODING and saved['variant']==variant and saved['seed']==p['seed']
 assert saved['arch']==arch and saved['objective']==obj
 mu=None if saved['mean']is None else saved['mean'].numpy();sd=None if saved['std']is None else saved['std'].numpy()
 if arch=='mlp':assert mu.shape==sd.shape==(133,) and np.all(sd>0)
 else:assert mu is None and sd is None
 model=model_api.make_model(arch,None if mu is None else len(mu));model.load_state_dict(saved['state_dict'],strict=True);model.eval()
 return saved,model,arch,mu,sd
def dataset(root,preproof,models):
 t=time.perf_counter();folds=[load_test(root,n,preproof)for n in TEST];d=model_api.base.merge(folds);d['graphs_v3']={}
 for f in folds:d['graphs_v3'].update(f['graphs_v3'])
 assert len(d['presentations'])==len(set(d['presentations']))==64 and set(d['graphs'])==set(d['graphs_v3'])
 assert all(g.split=='test'for g in d['groups'])
 for p,_ in models:
  assert set(p['trainFamilies']).isdisjoint(d['families']) and set(p['trainIds']).isdisjoint(d['presentations'])
 return d,{'hashes':d['hashes'],'presentations':len(d['presentations']),'states':len(d['graphs']),'groups':len(d['groups']),
  'pairs':sum(len(g.pairs)for g in d['groups']),'foldAudits':[f['audit']for f in folds]},time.perf_counter()-t
def metrics(d,s):return model_api.metrics(d['groups'],s)
def score_all(d,p,weights):
 _,model,arch,mu,sd=restore(p,weights);groups=d['groups'];out={};t=time.perf_counter()
 with torch.no_grad():
  for gs in model_api.sibling_ranker.frontier_batches([g for g in groups if g.children],d['graphs_v3'],model_api.MAX_GRAPHS,model_api.MAX_NODES):
   kk=list(dict.fromkeys(c.id for g in gs for c in g.children));s,_=model_api.score(model,arch,d,gs,kk,mu,sd)
   assert not out.keys()&set(kk);out.update(zip(kk,s.tolist()))
 assert set(out)==set(d['graphs'])
 wall=time.perf_counter()-t
 return {'variant':p['variant'],'seed':p['seed'],'modelSha256':p['modelSha256'],'inferenceSeconds':wall,
  'residual':metrics(d,out),'pairTieOnly':metrics(d,model_api.tie_only(groups,d['pair_symbolic'],out))}
def main():
 a=argparse.ArgumentParser();a.add_argument('stage',choices=('verify-models','prelabel','audit','evaluate'))
 a.add_argument('--archives',type=Path,required=True);a.add_argument('--lock-dir',type=Path,required=True)
 a.add_argument('--root',type=Path);a.add_argument('--model-proof',type=Path,required=True);a.add_argument('--prelabel-proof',type=Path)
 a.add_argument('--audit-proof',type=Path);a.add_argument('--out',type=Path);a.add_argument('--native-preflight',action='store_true')
 q=a.parse_args();torch.set_num_threads(2);torch.set_num_interop_threads(1);torch.use_deterministic_algorithms(True)
 L,V,models,proof=verify_models(q.archives,q.lock_dir)
 if q.stage=='verify-models':
  checks=[]
  for p,w in models:
   saved,_,_,_,_=restore(p,w)
   if q.native_preflight:
    from audit_frozen_dynamic_policy import audit_saved
    checks.append({'variant':p['variant'],'seed':p['seed'],'audit':audit_saved(saved)})
  put(q.model_proof,proof|{'allCheckpointSchemasVerified':True,'nativeSyntheticPreflight':checks});return
 prev=read(q.model_proof);assert prev['allCheckpointSchemasVerified'] and all(prev[k]==v for k,v in proof.items())
 assert q.root is not None and q.prelabel_proof is not None
 pre=check_prelabel(q.root,L,proof,q.stage=='prelabel')
 prep={'modelProofSha256':sha(q.model_proof),'testPrelabels':pre}
 if q.stage=='prelabel':put(q.prelabel_proof,prep);return
 assert read(q.prelabel_proof)==prep
 d,audit,seconds=dataset(q.root,pre,models)
 receipt={'prelabelProofSha256':sha(q.prelabel_proof),'modelProofSha256':sha(q.model_proof),'independentAudit':audit}
 if q.stage=='audit':
  assert q.audit_proof is not None;put(q.audit_proof,receipt);print(json.dumps(receipt));return
 assert q.audit_proof is not None and read(q.audit_proof)==receipt and q.out is not None
 report={'scope':'blind test64 after all 21 archive/protocol/model hashes locked; no fit/model selection; static fixed-subtree work proxy; independent set-GAC and full solution count',
  'modelProofSha256':sha(q.model_proof),'prelabelProofSha256':sha(q.prelabel_proof),'auditProofSha256':sha(q.audit_proof),
  'modelLockCommit':LOCK_COMMIT,'validationLockCommit':VALIDATION_COMMIT,'audit':audit,'loadSeconds':seconds,
  'baselines':{k:metrics(d,s)for k,s in (('grammar',{}),('symbolic',d['symbolic']),('pair',d['pair_symbolic']))},'models':[]}
 for p,w in models:
  row=score_all(d,p,w);report['models'].append(row)
  print(p['variant'],p['seed'],row['residual']['work'],row['pairTieOnly']['work'],flush=True)
 assert len(report['models'])==21;put(q.out,report)
if __name__=='__main__':main()
