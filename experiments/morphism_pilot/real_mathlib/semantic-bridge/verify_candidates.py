import json, sys, pathlib
d=pathlib.Path(sys.argv[1])
pairs=[p for p in json.loads(pathlib.Path(sys.argv[2]).read_text()) if p['split']=='test']
lines=['import SemanticBridgeFixture','open Set SemanticBridgeFixture','universe v']
for target in pairs:
    args=' '.join(['s','t','u'][:target['arity']])
    lines+=['example {α : Type v} ('+args+' : Set α) : '+target['target']+' := by','  ext x']
    for candidate in pairs:
        if candidate==target or candidate['arity']>target['arity']: continue
        terms=' '.join('(x ∈ '+a+')' for a in ['s','t','u'][:candidate['arity']])
        lines+=['  fail_if_success exact source_'+candidate['id']+' '+terms]
    lines+=['  exact source_'+target['id']+' '+' '.join('(x ∈ '+a+')' for a in ['s','t','u'][:target['arity']])]
(d/'VerifyCandidates.lean').write_text('\n'.join(lines)+'\n')
