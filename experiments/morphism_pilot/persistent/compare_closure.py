import json
from collections import Counter
from pathlib import Path
import sys

root = Path(sys.argv[1])
load = lambda f: [json.loads(x) for x in f.read_text().splitlines()]
stock, deep = [load(root / p / 'persistent-rows.jsonl') for p in ('stock', 'deep')]
qs, qd = [load(root / p / 'persistent-queries.jsonl') for p in ('stock', 'deep')]
assert len(qs) == len(qd) == 1 and qs[0]['query'] == qd[0]['query']
for k in ('candidateCapUserHeartbeats','tested','repeats','seed','environmentFingerprint','futureTargetAbsent'):
    assert qs[0][k] == qd[0][k]
assert qs[0]['candidateCapUserHeartbeats'] == 100000 and qs[0]['futureTargetAbsent']
key = lambda r: (r['candidateId'], r['repeat'])
a,b = [{key(r): r for r in x} for x in (stock,deep)]
assert set(a) == set(b) and len(a) == len(stock) == len(deep)
for k in a:
    assert a[k]['order'] == b[k]['order'] and a[k]['features'] == b[k]['features']
    assert a[k]['split'] == b[k]['split'] == 'val'
    assert b[k]['closurePolicy'] == 'library-depth2-terminal-grind'
def stats(data):
    x = sorted(r['elapsedNanos'] for r in data)
    q = lambda p: x[int((len(x)-1)*p)] if x else None
    return {'statuses': dict(Counter(r['status'] for r in data)), 'elapsedNanos': {'min':q(0),'median':q(.5),'p90':q(.9),'max':q(1),'sum':sum(x)}, 'distinctCertified':len({r['candidateId'] for r in data if r['success']}), 'certifiedDependencies': {r['candidateId']:r['proofDirectDependencies'] for r in data if r['success']}}
summary = {'scope':'proof-inspected historical val feasibility; not hidden; no ranking gain claim', 'capUserHeartbeats':100000, 'sameRootCandidates':True,'sameOrderAndFeatures':True, 'sameHistoricalEnvironment':True,'stock':stats(stock),'deeper':stats(deep),'newlyCertifiedTrials':sum(b[k]['success'] and not a[k]['success'] for k in a),'regressedCertifiedTrials':sum(a[k]['success'] and not b[k]['success'] for k in a),'hiddenLabelsGenerated':False}
(root/'closure-comparison.json').write_text(json.dumps(summary, indent=2)+'\n')
print(json.dumps(summary,indent=2))
