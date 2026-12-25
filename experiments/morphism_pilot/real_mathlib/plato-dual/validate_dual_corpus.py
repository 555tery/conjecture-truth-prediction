import collections,json,hashlib,sys
from pathlib import Path
D=Path(sys.argv[1]); P=json.loads((D/'dual-pairs.json').read_text()); N=json.loads((D/'evaluator-names.json').read_text())
rows=[json.loads(x) for x in (D/'dual-graphs.jsonl').read_text().splitlines() if x]; G={x['id']:x['graph'] for x in rows}
assert len(G)==len(rows)==2*len(P)>0
assert len({x['pairId'] for x in P})==len(P)==len(N)
assert {x['pairId'] for x in P}=={x['pairId'] for x in N}
assert len({x[k] for x in N for k in ('sourceName','targetName')})==2*len(P)
assert len({x[k] for x in P for k in ('sourceId','targetId')})==2*len(P)
assert {x[k] for x in P for k in ('sourceId','targetId')}==set(G)
assert all(set(x)=={'id','graph'} for x in rows)
assert all(set(x)=={'pairId','split','family','module','sourceId','targetId'} for x in P)
moduleSplit=collections.defaultdict(set); familySplit=collections.defaultdict(set); splitModules=collections.defaultdict(set); counts=collections.Counter(); duplicatePairs=collections.Counter(); graphSplit={}
for p in P:
    m=p['module']; expected=('validation','interval') if m.startswith('Mathlib.Order.Interval') else ('validation','topology_order') if m.startswith('Mathlib.Topology.Order') else ('test','order_hom') if m.startswith('Mathlib.Order.Hom') else ('test','monotone') if m.startswith('Mathlib.Order.Monotone') else ('test','ordered_algebra') if m.startswith('Mathlib.Algebra.Order') else ('train','order_core') if m.startswith('Mathlib.Order.') else None
    assert expected==(p['split'],p['family']); moduleSplit[m].add(p['split']); familySplit[p['family']].add(p['split']); splitModules[p['split']].add(m); counts[p['split']]+=1
    for id in (p['sourceId'],p['targetId']): graphSplit[id]=p['split']
assert set(counts)=={'train','validation','test'} and all(len(x)==1 for x in moduleSplit.values()) and all(len(x)==1 for x in familySplit.values())
assert max(collections.Counter(p['module'] for p in P).values())<=8
assert max(collections.Counter(p['family'] for p in P).values())<=96
H={}
for id,g in G.items():
    assert set(g)=={'schema','maxDepth','definitionValues','roots','symbols','nodes'}
    assert g['schema']=='lean-expr-dag-v1' and g['definitionValues'] is False and g['maxDepth']==1 and len(g['roots'])==1
    root=g['symbols'][g['roots'][0]]; assert root['kind']=='theorem' and root['type'] is not None
    assert all(s['value'] is None for s in g['symbols'])
    H[id]=hashlib.sha256(json.dumps(g,sort_keys=True,separators=(',',':')).encode()).hexdigest()
for p in P:
    if H[p['sourceId']]==H[p['targetId']]: duplicatePairs[p['split']]+=1
hashSplits=collections.defaultdict(set)
for id,h in H.items():hashSplits[h].add(graphSplit[id])
report={'eligibleSelectedPairs':len(P),'graphs':len(G),'splitPairs':dict(counts),'splitModules':{k:len(v) for k,v in splitModules.items()},'structurallyIdenticalRawPairs':dict(duplicatePairs),'rawGraphHashOverlapAcrossSplits':sum(len(v)>1 for v in hashSplits.values()),'proofValuesExposed':False,'graphHashesAreRawNotCanonical':True,'sha256':{f:hashlib.sha256((D/f).read_bytes()).hexdigest() for f in ('dual-pairs.json','dual-graphs.jsonl','evaluator-names.json')}}
(D/'dual-audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
