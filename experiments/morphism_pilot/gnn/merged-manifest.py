import argparse,collections,gzip,hashlib,importlib.util,io,json,math,sys
from pathlib import Path
import numpy as np

FILES={
 'equational':'equational-graphs.jsonl.gz',
 'category':'category-graphs.jsonl.gz',
 'constructor':'constructor-graphs.jsonl.gz',
}
FROZEN='frozen-family-split/equational-graphs.jsonl.gz'
EXPECTED={'equational':39102,'category':22072,'constructor':23651}
ORDER='equational-order-boolean'
WORD='equational-word-monoid'
SEMIRING='equational-commutative-semiring'
CATEGORY='equational-acyclic-category'
PRODUCT='equational-free-constructor-products'
FAMILIES=[ORDER,WORD,SEMIRING,CATEGORY,PRODUCT]
BROAD={ORDER:'order-boolean',SEMIRING:'commutative-monoid-semiring',
       WORD:'composition-product',CATEGORY:'composition-product',PRODUCT:'composition-product'}
POLICIES={
 'original':{ORDER:'train',WORD:'validation',SEMIRING:'test',CATEGORY:'reserved',PRODUCT:'reserved'},
 'augmented-original':{ORDER:'train',WORD:'validation',SEMIRING:'test',CATEGORY:'train',PRODUCT:'train'},
 'fresh-expanded-strict':{ORDER:'validation',WORD:'train',SEMIRING:'test',CATEGORY:'train',PRODUCT:'train'},
 'fresh-composition-heldout':{ORDER:'train',WORD:'test',SEMIRING:'validation',CATEGORY:'test',PRODUCT:'test'},
}
STRICT={'fresh-expanded-strict','fresh-composition-heldout'}
def digest_file(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def jsonkey(x):
 return json.dumps(x,separators=(',',':'),ensure_ascii=False)
def digest(x):
 return hashlib.sha256(jsonkey(x).encode()).hexdigest()
def read_records(p):
 with gzip.open(p,'rt',encoding='utf-8') as f:
  for line in f:
   if line.strip():yield json.loads(line)
def graph_payload(d):
 # Edge order has no semantics; use canonical sorted triples.
 return digest([d['nodes'],sorted(d['edges'])])
def base_payload(d):
 mask=[i for i,row in enumerate(d['nodes']) if row[18]==0]
 ix={old:new for new,old in enumerate(mask)}
 nodes=[d['nodes'][i] for i in mask]
 edges=sorted([ix[a],ix[b],r] for a,b,r in d['edges'] if a in ix and b in ix)
 return nodes,edges
def wl_base(d,rounds=5):
 nodes,edges=base_payload(d)
 adj=[[] for _ in nodes]
 for a,b,r in edges:adj[a].append((r,b));adj[b].append((r+16,a))
 colors=[digest(x) for x in nodes]
 for _ in range(rounds):
  colors=[digest([colors[i],sorted((r,colors[j]) for r,j in adj[i])]) for i in range(len(nodes))]
 return digest(sorted(colors))
def stats():
 return {'records':0,'positive':0,'negative':0,'presentations':set(),'nodes':0,'edges':0,'ones':np.zeros(32,dtype=np.int64)}
def update(s,d,arr,pid):
 s['records']+=1;s['positive']+=d['label'];s['negative']+=1-d['label'];s['presentations'].add(pid)
 s['nodes']+=len(arr);s['edges']+=len(d['edges']);s['ones']+=arr.sum(axis=0,dtype=np.int64)
def combine(ss):
 a=stats()
 for s in ss:
  for k in ('records','positive','negative','nodes','edges'):a[k]+=s[k]
  a['presentations'].update(s['presentations']);a['ones']+=s['ones']
 return a
def serial(s):
 n=s['nodes'];ones=s['ones'];mean=ones/n if n else np.zeros(32);std=np.sqrt(np.maximum(0.,mean-mean*mean));std=np.where(std>1e-6,std,1.)
 return {'records':s['records'],'positive':s['positive'],'negative':s['negative'],'presentations':len(s['presentations']),
         'nodes':n,'edges':s['edges'],'featureOnes':ones.tolist(),'featureMean':mean.tolist(),'featureStd':std.tolist(),
         'meanFloat32':mean.astype(np.float32).tolist(),'stdFloat32':std.astype(np.float32).tolist()}
def validate(d):
 assert set(d)=={'id','family','split','nodes','edges','label'}
 assert d['family'] in FAMILIES and d['label'] in (0,1)
 a=np.asarray(d['nodes'])
 assert a.ndim==2 and a.shape[1]==32 and len(a)>0
 assert ((a==0)|(a==1)).all() and (a[:,16:19].sum(axis=1)==1).all()
 assert (a[:,0:8].sum(axis=1)==1).all() and (a[:,20:25].sum(axis=1)==1).all()
 E=np.asarray(d['edges'])
 assert E.ndim==2 and E.shape[1]==3
 assert np.issubdtype(E.dtype,np.integer) and (E>=0).all() and (E[:,:2]<len(a)).all() and (E[:,2]<16).all()
 return a
def frozen_checkpoint_audit(base,normalization):
 # Use the already vetted restricted, allowlisted float-storage checkpoint reader; no torch/training.
 path=base/'inference-bench/frozen_numpy_inference.py'
 if not path.exists():return {'status':'reader-not-present'}
 spec=importlib.util.spec_from_file_location('frozen_numpy_inference',path)
 module=importlib.util.module_from_spec(spec);sys.modules[spec.name]=module;spec.loader.exec_module(module)
 results=[]
 expected_m=np.asarray(normalization['meanFloat32'],np.float32);expected_s=np.asarray(normalization['stdFloat32'],np.float32)
 for ck in sorted((base/'checkpoints').glob('*/checkpoint.pt')):
  try:
   _,weights,sha=module.load_checkpoint(ck)
   m=weights['feature_mean'];s=weights['feature_std']
  except Exception as e:
   results.append({'checkpoint':str(ck.relative_to(base)),'status':'unavailable','error':str(e)})
   continue
  md=float(np.max(np.abs(m-expected_m)));sd=float(np.max(np.abs(s-expected_s)))
  assert np.allclose(m,expected_m,rtol=0,atol=2e-7) and np.allclose(s,expected_s,rtol=0,atol=2e-7),(ck,md,sd)
  results.append({'checkpoint':str(ck.relative_to(base)),'sha256':sha,'meanMaxAbsDiff':md,'stdMaxAbsDiff':sd,'bitwiseEqual':bool(np.array_equal(m,expected_m) and np.array_equal(s,expected_s)),'status':'pass'})
 return {'status':'checked','results':results}
def audit(base,out):
 out.mkdir(parents=True,exist_ok=True)
 snapshots={k:{'file':f,'sha256':digest_file(base/f),'recordsExpected':EXPECTED[k]} for k,f in FILES.items()}
 frozen={'file':FROZEN,'sha256':digest_file(base/FROZEN)}
 original={}
 for d in read_records(base/FROZEN):
  assert d['id'] not in original
  original[d['id']]=(d['family'],d['split'],d['label'],graph_payload(d))
 assert len(original)==EXPECTED['equational']
 allids=set();family_stats={f:stats() for f in FAMILIES};presentations={};hashes=collections.defaultdict(list);base_hashes=collections.defaultdict(list);wl_hashes=collections.defaultdict(list)
 sources={};collisions={}
 assignment=out/'assignments.jsonl.gz'
 with open(assignment,'wb') as raw, gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as writer:
  for source,file in FILES.items():
   meta=json.loads((base/file.replace('.jsonl.gz','-metadata.json')).read_text())
   problems={p['id']:p for p in meta['problems']}
   sources[source]={'records':0,'presentations':len(problems),'metadataSha256':digest_file(base/file.replace('.jsonl.gz','-metadata.json'))}
   seenp=set()
   for d in read_records(base/file):
    arr=validate(d)
    rowid=d['id'];pid,idx=rowid.rsplit('-',1);idx=int(idx)
    assert rowid not in allids;allids.add(rowid)
    assert pid in problems;pm=problems[pid]
    states=pm['states'];assert 0<=idx<len(states) and states[idx]['label']==d['label']
    assert pm['family']==d['family']
    fam=d['family'];payload=graph_payload(d)
    if source=='equational':
     f,s,y,h=original[rowid]
     assert (f,s,y,h)==(fam,POLICIES['original'][fam],d['label'],payload)
    else:assert rowid not in original
    if pid in presentations:
     assert presentations[pid]==(source,fam)
    else:
     presentations[pid]=(source,fam)
     bh=digest(base_payload(d));wh=wl_base(d)
     base_hashes[bh].append((pid,fam));wl_hashes[wh].append((pid,fam))
    seenp.add(pid);sources[source]['records']+=1
    update(family_stats[fam],d,arr,pid)
    hashes[payload].append((rowid,fam,d['label']))
    record={'id':rowid,'presentation':pid,'source':source,'family':fam,'broadGroup':BROAD[fam],
            'payloadSha256':payload,'label':d['label'],'splits':{name:s[fam] for name,s in POLICIES.items()}}
    writer.write((jsonkey(record)+'\n').encode())
   assert sources[source]['records']==EXPECTED[source]
   assert seenp==set(problems)
   print('audited',source,sources[source],flush=True)
 assert set(original)<=allids and len(allids)==sum(EXPECTED.values())
 policy_reports={}
 for name,policy in POLICIES.items():
  ss={s:serial(combine(family_stats[f] for f in FAMILIES if policy[f]==s)) for s in ('train','validation','test','reserved')}
  assert all(ss[s]['positive']>0 and ss[s]['negative']>0 for s in ('train','validation','test'))
  if name in STRICT:
   for g in set(BROAD.values()):assert len({policy[f] for f in FAMILIES if BROAD[f]==g})==1
  if name in ('original','augmented-original'):
   assert all(policy[f]=='validation' if oldsplit=='validation' else policy[f]=='test' if oldsplit=='test' else policy[f]=='train' for f,oldsplit,_,_ in original.values())
  def crossing(groups,rows):
   return [values for values in groups.values() if len({policy[r[1]] for r in values if policy[r[1]]!='reserved'})>1]
  cp=crossing(hashes,False);cb=crossing(base_hashes,False);cw=crossing(wl_hashes,False)
  policy_reports[name]={'families':{s:[f for f in FAMILIES if policy[f]==s] for s in ss},
                        'counts':ss,'crossSplitExactPayloadClasses':len(cp),'crossSplitExactBaseClasses':len(cb),'crossSplitBaseWL5Classes':len(cw),
                        'crossSplitExamples':{'payload':cp[:10],'base':cb[:10],'wl5':cw[:10]},
                        'normalization':ss['train'],'strictBroadFamilySplit':name in STRICT or name=='original'}
  assert not cp and not cb,('direct graph leakage',name)
  assert not cw,('base WL similarity leakage',name)
  print(name,{s:ss[s]['records'] for s in ss},flush=True)
 multi=[v for v in hashes.values() if len(v)>1]
 mixed=[v for v in multi if len({r[2] for r in v})>1]
 collisions={'exactDuplicateClasses':len(multi),'exactDuplicateRows':sum(map(len,multi)),
             'mixedLabelClasses':len(mixed),'mixedLabelRows':sum(map(len,mixed)),
             'mixedExamples':mixed[:15],'payloadClasses':len(hashes)}
 checkpoints=frozen_checkpoint_audit(base,policy_reports['original']['normalization'])
 manifest={'version':'merged-1','totalRecords':len(allids),'totalPresentations':len(presentations),'sources':snapshots,'sourceAudit':sources,
           'originalFrozen':frozen,'frozenPayloadsMatched':len(original),'assignmentManifest':{'file':assignment.name,'sha256':digest_file(assignment)},
           'families':{f:serial(s) for f,s in family_stats.items()},'broadGroups':BROAD,'policies':policy_reports,
           'exactCollisionAudit':collisions,'checkpointNormalizationAudit':checkpoints,
           'limitations':['base WL5 is a similarity diagnostic, not full graph-isomorphism proof','generated presentations are correlated; semantic equivalence not exhaustively audited','augmented-original is named-family disjoint but composition-related category and word families cross split','fresh policies require new random initialization and must not be reported as original frozen experiment']}
 (out/'MERGED_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
 print('manifest',out/'MERGED_MANIFEST.json','collision',collisions,'checkpoint',checkpoints,flush=True)
 return manifest
def materialize(base,out,policy,dest):
 manifest=json.loads((out/'MERGED_MANIFEST.json').read_text())
 assert policy in POLICIES
 assert manifest['policies'][policy]['crossSplitExactPayloadClasses']==0
 for s,record in manifest['sources'].items():assert digest_file(base/record['file'])==record['sha256']
 assert digest_file(base/FROZEN)==manifest['originalFrozen']['sha256']
 observed=collections.Counter()
 dest.parent.mkdir(parents=True,exist_ok=True)
 with open(dest,'wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as gz:
  for s,file in FILES.items():
   for d in read_records(base/file):
    d['split']=POLICIES[policy][d['family']]
    if d['split']=='reserved':continue
    observed[d['split']]+=1
    gz.write((jsonkey(d)+'\n').encode())
 assert dict(observed)=={s:manifest['policies'][policy]['counts'][s]['records'] for s in ('train','validation','test')}
 print('materialized',policy,dict(observed),digest_file(dest))
def main():
 parser=argparse.ArgumentParser()
 parser.add_argument('base',type=Path);parser.add_argument('output',type=Path)
 parser.add_argument('--materialize',choices=POLICIES)
 parser.add_argument('--destination',type=Path)
 args=parser.parse_args()
 if args.materialize:
  if not args.destination:parser.error('--destination is required with --materialize')
  materialize(args.base,args.output,args.materialize,args.destination)
 else:audit(args.base,args.output)
if __name__=='__main__':main()
