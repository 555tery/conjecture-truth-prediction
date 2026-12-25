import argparse,collections,itertools,json,math,time
from pathlib import Path
import torch
import linear_gnn_adapter as linear
import diverse_loader as diverse
import occurrence_graph,occurrence_pair_graph,graph_model,cost_regret_ranker,sibling_ranker,post_gac_residual
ARTIFACT_ID=17843852857
SOURCE_RUN=51774416551
PROTOCOL_SHA='47b204afccb7686b4887a2384ce838ff9ab19f71e999d9c04e831e70942d5e25'
SEEDS=(17,71,271)
COHORTS=(30,60,120)
VAL=('validation-a','validation-b')
def shas(mods):
 return {Path(m.__file__).name:linear.sha(Path(m.__file__)) for m in mods}
def checked_models(models,linear_audit):
 pp=models/'GNN_CURVE_PROTOCOL.json';assert linear.sha(pp)==PROTOCOL_SHA
 p=json.loads(pp.read_text())
 assert p['scope']=='physically train-only fixed cohorts, no validation/test access'
 assert p['encoding']==linear.ENCODING=='occurrence-local-v2' and p['steps']==400 and p['tieRoundDigits']==12
 assert p['seeds']==list(SEEDS) and p['missing']==[480,1200] and p['cohortSizes']==[30,60,120,480,1200]
 assert p['architectures']==['gnn-residual','mlp-residual'] and p['objective']=='per-group normalized log1p absolute branch-regret weighted pair logistic'
 actual=shas((linear,graph_model,cost_regret_ranker,sibling_ranker,post_gac_residual,occurrence_graph))
 assert p['sourceHashes']==actual and str(p['torchVersion'])==str(torch.__version__)
 assert p['encodingSha256']==actual['occurrence_graph.py']
 assert len(p['trainHashes'])==1 and p['trainHashes'][0]['global']==linear.sha(linear_audit)
 old=json.loads(linear_audit.read_text());t=old['cohorts']['train']
 assert t['split']=='train' and t['count']==120 and t['prelabelSha256']==p['trainHashes'][0]['prelabel']
 assert len(set(p['trainPresentationIds']))==len(p['trainPresentationIds'])==120
 assert set(p['trainFamilies'])=={'linear-signed-nae3'}
 expected=set(itertools.product(COHORTS,('mlp','gnn'),SEEDS));seen=set();batches={}
 for m in p['models']:
  k=(m['cohort'],m['arch'],m['seed']);assert k in expected and k not in seen;seen.add(k)
  assert m['file']==f'{k[0]}-{k[1]}-{k[2]}.pt' and linear.sha(models/m['file'])==m['sha256']
  info=m['training'];assert info['steps']==400
  digest=info['groupBatchSha256'];z=(k[0],k[2])
  if z in batches:assert batches[z]==digest
  else:batches[z]=digest
 assert seen==expected and len(p['models'])==18
 return p,t['hashManifestSha256']
def load_validation(root,p,old_ledger_sha):
 t=time.perf_counter();folds=[diverse.load_fold(root/n,'validation',(),VAL,occurrence_pair_graph) for n in VAL]
 d=diverse.merge(folds);assert len(d['presentations'])==len(set(d['presentations']))==64
 assert all(g.split=='validation' for g in d['groups'])
 assert set(p['trainFamilies']).isdisjoint(d['families']) and set(p['trainPresentationIds']).isdisjoint(d['presentations'])
 a=json.loads((root/'PRELABEL_GLOBAL_AUDIT.json').read_text())
 assert a['oldFingerprintOverlap']==0 and a['oldLabelsRead'] is False
 assert old_ledger_sha in {x['sha256']for x in a['oldHashLedgersCompared']}
 assert len({x['global']for x in d['hashes']})==1 and len({x['pairAudit']for x in d['hashes']})==1
 return d,time.perf_counter()-t
def rounded(x):return round(float(x),12)
def tie_only(groups,primary,learned):
 out={}
 for g in groups:
  v={c.id:(rounded(primary[c.id]),rounded(learned[c.id]))for c in g.children}
  rank={x:j for j,x in enumerate(sorted(set(v.values())))}
  out.update({k:rank[x]for k,x in v.items()})
 return out
def metrics(groups,scores):
 out=linear.metrics(groups,scores);stats=collections.defaultdict(collections.Counter)
 for g in groups:
  for p in g.pairs:
   a=rounded(scores.get(p.preferred,0.));b=rounded(scores.get(p.other,0.));w=abs(p.delta)
   for k in (p.kind,g.family+':'+p.kind):
    z=stats[k];z['pairs']+=1;z['wins']+=int(a>b);z['ties']+=int(a==b)
    z['absWeight']+=w;z['absWeightedCorrect']+=w*(1 if a>b else .5 if a==b else 0)
 out['byPairType']={k:dict(z)|{'absoluteWeightedConcordance':z['absWeightedCorrect']/z['absWeight']} for k,z in stats.items()}
 return out
def main():
 p=argparse.ArgumentParser();p.add_argument('--models',type=Path,required=True);p.add_argument('--linear-audit',type=Path,required=True)
 p.add_argument('--validation-root',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
 a=p.parse_args();assert not a.out.exists()
 torch.set_num_threads(2);torch.set_num_interop_threads(1);torch.use_deterministic_algorithms(True)
 p,old=checked_models(a.models,a.linear_audit);d,prep=load_validation(a.validation_root,p,old)
 groups=d['groups']
 out={'scope':'new diverse validation64 only, existing frozen 18 linear models, no fitting; offline static frontier work proxy',
  'artifactId':ARTIFACT_ID,'sourceRun':SOURCE_RUN,'protocolSha256':PROTOCOL_SHA,'validationHashes':d['hashes'],
  'validationIds':d['presentations'],'validationFamilies':sorted(d['families']),'trainFamilies':p['trainFamilies'],
  'loaderSecondsIncludingUnusedV3Rebuild':prep,'sourceHashes':shas((linear,diverse,graph_model,cost_regret_ranker,sibling_ranker,post_gac_residual,occurrence_graph,occurrence_pair_graph))|{Path(__file__).name:linear.sha(Path(__file__))},
  'baselines':{k:metrics(groups,s)for k,s in (('grammar',{}),('symbolic',d['symbolic']),('pair',d['pair_symbolic']))},'models':[]}
 for m in p['models']:
  saved=torch.load(a.models/m['file'],map_location='cpu',weights_only=True)
  assert saved['version']=='linear-occurrence-v2-ranker-v1' and saved['arch']==m['arch']
  scores,wall=linear.predict(saved,d,p['maxGraphs'],p['maxNodes'])
  assert set(scores)==set(d['graphs'])
  out['models'].append({**{k:m[k]for k in ('cohort','arch','seed','sha256')},'residual':metrics(groups,scores),
   'pairTieOnly':metrics(groups,tie_only(groups,d['pair_symbolic'],scores)),'inferenceSeconds':wall})
  print(m['cohort'],m['arch'],m['seed'],'static-work',out['models'][-1]['residual']['work'],'pair-tie-work',out['models'][-1]['pairTieOnly']['work'],flush=True)
 a.out.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
