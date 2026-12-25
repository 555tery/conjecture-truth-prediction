"""Frozen dynamic native benchmark, called only after independent test-label/lock audit.
This module never discovers or opens test datasets or model archives. Verified inputs are passed by
metadata's evaluator. All 21 locked checkpoints, both policies, 4 exact baselines, three repeats.
"""
import collections,hashlib,json,math,random,statistics,time
from pathlib import Path
from types import SimpleNamespace
from dynamic_graph_callback import FrozenDynamicPolicy
from native_exact_solver import exact_search
from audit_frozen_dynamic_policy import audit_saved

BASELINES=('grammar','scalar','pair','probe-pair')
POLICIES=('full','pairTieOnly')
SEED=82615
REPEATS=3

def preflight_models(verified_checkpoints):
 """`verified_checkpoints`: iterable of {saved, modelSha256, protocolSha256} from lock verifier.
 Run before reading test label manifests. No training. Synthetic actual-checkpoint parity mandatory.
 """
 import diverse_gnn_adapter as adapter
 expected={(v,s)for v in adapter.VARIANTS for s in adapter.SEEDS};out={};audits={};t0=time.perf_counter()
 for record in verified_checkpoints:
  saved=record['saved'];variant=saved['variant'];seed=int(saved['seed']);key=(variant,seed)
  assert key in expected and key not in out and saved['encoding']==adapter.ENCODING
  assert (saved['arch'],saved['objective'])==adapter.VARIANTS[variant]
  for h in ('modelSha256','protocolSha256'):
   assert isinstance(record[h],str)and len(record[h])==64 and all(v in '0123456789abcdef'for v in record[h])
  # The supplied checkpoint must already have been validated against its locked archive SHA and protocol.
  audit=audit_saved(saved);assert audit['recursiveParity']==4 and audit['scoreComparisons']>0
  p=FrozenDynamicPolicy.from_saved(saved);out[key]=dict(model=p.model,arch=p.arch,mu=p.mu,sd=p.sd,modelSha256=record['modelSha256'],protocolSha256=record['protocolSha256']);audits[f'{variant}-{seed}']=audit
 assert set(out)==expected and len(out)==21
 return out,dict(scope='synthetic actual fixed checkpoints, exact cached/reference score and recursive parity; no test data',preflightSeconds=time.perf_counter()-t0,models=audits)

def check_specs(verified_specs):
 """Strictly test split, exact expected outcome retained ONLY in wrapper, never native ranker input."""
 out={};truth={}
 for s in verified_specs:
  assert s['split']=='test' and s['id']not in out and isinstance(s['fullSolutions'],int) and s['fullSolutions']>=0
  n=len(s['domainSizes']);ds=tuple(s['domainSizes']);assert n>0 and all(type(v)is int and 0<v<64 for v in ds)
  tables=[]
  for t in s['tables']:
   scope=tuple(t['scope']);rows=tuple(map(tuple,t['allowedRows']));assert scope and len(set(scope))==len(scope) and all(0<=i<n for i in scope)
   assert rows and len(set(rows))==len(rows) and all(len(row)==len(scope)and all(0<=v<ds[i]for i,v in zip(scope,row))for row in rows)
   tables.append(dict(scope=scope,allowedRows=rows))
  # Deliberately strip family, split and all gold counts before exact search.
  out[s['id']]=dict(id=s['id'],domainSizes=ds,tables=tables);truth[s['id']]=int(s['fullSolutions']>0)
 assert len(out)==64, f'frozen test must contain all 64 roots, got {len(out)}'
 return out,truth

def witness_audit(spec,result,expected):
 assert result['h']==expected and int(result['witness']is not None)==expected
 if expected:
  w=tuple(result['witness']);assert len(w)==len(spec['domainSizes'])and all(0<=v<d for v,d in zip(w,spec['domainSizes']))
  assert all(tuple(w[i]for i in t['scope'])in set(t['allowedRows'])for t in spec['tables'])
 return True

def model_id(k):return f'{k[0]}-{k[1]}'

def plan(models,ids,repeats=REPEATS):
 assert repeats==REPEATS
 all_modes=[*BASELINES,*[f'{model_id(k)}/{p}'for k in sorted(models)for p in POLICIES]];assert len(all_modes)==46 and len(set(all_modes))==46
 rng=random.Random(SEED);out=[]
 for rep in range(repeats):
  ms=all_modes[:];xs=sorted(ids);rng.shuffle(ms);rng.shuffle(xs);out.append(dict(repeat=rep,methods=ms,rootOrder=xs))
 return out

def bootstrap_delta(a,b,seed=SEED):
 assert set(a)==set(b);v=[a[k]-b[k]for k in sorted(a)];rng=random.Random(seed);boot=sorted(statistics.mean(rng.choices(v,k=len(v)))for _ in range(5000));return dict(totalDelta=sum(v),wins=sum(x<0 for x in v),ties=sum(x==0 for x in v),losses=sum(x>0 for x in v),meanDelta95=[boot[125],boot[-126]])

def summarize(run):
 out={}
 for method,reps in run.items():
  assert len(reps)==REPEATS
  # Same method exact deterministic work/witness across repeats. No witness parity required between different valid methods.
  first={r['id']:(r['work'],r['h'],r['witness'])for r in reps[0]['rows']}
  for rep in reps[1:]:assert {r['id']:(r['work'],r['h'],r['witness'])for r in rep['rows']}==first
  counts=collections.Counter();policy=collections.Counter()
  for r in reps[0]['rows']:counts.update(r['nativeCounts']);policy.update(r['callbackCounts'])
  metrics={k:statistics.median(rep['totals'].get(k,0.)for rep in reps)for k in ('outerWallSeconds','nativeWallIncludingSetup','nativeFilterSeconds','nativeRankingExclusiveSeconds','nativeRankingInclusiveSeconds','nativeSetupSeconds','witnessAuditSeconds','callbackCacheSetupSeconds','callbackBuildSeconds','callbackTensorSeconds','callbackCollationAndModelSeconds','callbackPairSeconds')}
  out[method]=dict(work=sum(r['work']for r in reps[0]['rows']),verifiedPositiveRoots=sum(r['h']for r in reps[0]['rows']),counts=dict(counts),callbackCounts=dict(policy),median=metrics,wallSeconds=[rep['totals']['outerWallSeconds']for rep in reps],perPresentationWork={r['id']:r['work']for r in reps[0]['rows']},perPresentationMedianWall={qid:statistics.median(next(x['outerWallSeconds']for x in rep['rows']if x['id']==qid)for rep in reps)for qid in first})
 for method,x in out.items():
  for base in BASELINES:
   x['vs_'+base]=dict(work=bootstrap_delta(x['perPresentationWork'],out[base]['perPresentationWork']),wall=bootstrap_delta(x['perPresentationMedianWall'],out[base]['perPresentationMedianWall']))
 return out

def run_dynamic(verified_specs,models,preflight,verified_test_audit,lock_sha,out_path):
 """Only called by metadata after test lock + independent replay audit verified externally.
 `verified_test_audit` is a compact audit identity/summary supplied by metadata, not read here.
 Returns compact report; per-root JSONL checkpoint written outside measured wall.
 """
 import torch
 assert len(models)==21 and len(preflight['models'])==21
 assert isinstance(lock_sha,str)and len(lock_sha)==64
 assert isinstance(verified_test_audit,dict)and verified_test_audit.get('pass')is True
 assert torch.get_num_threads()==2 and torch.get_num_interop_threads()==1, 'fixed CPU thread budget required'
 assert torch.are_deterministic_algorithms_enabled(), 'deterministic torch mode required'
 specs,truth=check_specs(verified_specs);plans=plan(models,specs);mode_lookup={f'{model_id(k)}/{p}':(k,p)for k in models for p in POLICIES};out_path=Path(out_path)
 if out_path.exists()or out_path.with_suffix('.partial.jsonl').exists():raise RuntimeError('fresh output required')
 run={m:[]for m in plans[0]['methods']};positive=sum(truth.values());assert all(x in (0,1)for x in truth.values())
 with out_path.with_suffix('.partial.jsonl').open('x')as partial:
  for item in plans:
   for method in item['methods']:
    rows=[];tot=collections.Counter()
    for q in item['rootOrder']:
     spec=specs[q];t0=time.perf_counter();callback=None
     if method in BASELINES:r=exact_search(spec,mode=method)
     else:
      k,p=mode_lookup[method];m=models[k]
      callback=FrozenDynamicPolicy(m['model'],m['arch'],m['mu'],m['sd'],'cached',p);r=exact_search(spec,'callback',callback)
     st=time.perf_counter();witness_audit(spec,r,truth[q]);audit=time.perf_counter()-st;outer=time.perf_counter()-t0
     tm=r['seconds'];ct=callback.times if callback else {};cs=callback.counts if callback else {}
     row=dict(id=q,work=r['work'],h=r['h'],witness=r['witness'],outerWallSeconds=outer,nativeCounts=r['counts'],callbackCounts=dict(cs),nativeWallIncludingSetup=tm['wallIncludingSetup'],nativeFilterSeconds=tm.get('filter',0.),nativeRankingExclusiveSeconds=tm.get('rankingExclusive',0.),nativeRankingInclusiveSeconds=tm.get('rankingInclusive',0.),nativeSetupSeconds=tm['setup'],witnessAuditSeconds=audit,callbackCacheSetupSeconds=ct.get('cacheSetupSeconds',0.),callbackBuildSeconds=ct.get('buildSeconds',0.),callbackTensorSeconds=ct.get('tensorSeconds',0.),callbackCollationAndModelSeconds=ct.get('collationAndModelSeconds',0.),callbackPairSeconds=ct.get('pairSeconds',0.),unusedPrefetch=r.get('unusedPrefetch',0))
     assert math.isfinite(outer)and outer>=0;rows.append(row)
     for k,v in row.items():
      if k.endswith('Seconds')or k=='nativeWallIncludingSetup':tot[k]+=v
    assert len(rows)==len(specs)and sum(r['h']for r in rows)==positive
    rep=dict(method=method,repeat=item['repeat'],totals=dict(tot),rows=rows);run[method].append(rep)
    partial.write(json.dumps(rep,separators=(',',':'))+'\n');partial.flush()
    print(method,item['repeat'],'work',sum(r['work']for r in rows),'outer_wall',tot['outerWallSeconds'],flush=True)
 summary=summarize(run)
 report=dict(scope='prospective independently audited 64-root test only; all 21 locked checkpoints times full/pairTieOnly plus four shared exact native baselines; 3 shuffled method+root replications; all leaf witnesses verified against original exact tables; no model fitting/selection',lockSha256=lock_sha,testAudit=verified_test_audit,preflight=preflight,models={model_id(k):{j:v[j]for j in ('modelSha256','protocolSha256')}for k,v in models.items()},repeats=REPEATS,seed=SEED,cpuThreads=torch.get_num_threads(),interopThreads=torch.get_num_interop_threads(),plans=plans,roots=len(specs),verifiedPositiveRoots=positive,methodRuns=sum(map(len,run.values())),wallSemantics='outer includes fresh per-root callback creation, native setup/filter/ranking, graph cache setup/build/tensorization/model, and independent final witness check; rank exclusive and child sub-times diagnostic, DO NOT sum overlapping fields; one-time checkpoint load/preflight excluded and reported separately; same fixed CPU budget',summary=summary)
 out_path.write_text(json.dumps(report,indent=2)+'\n');return report
