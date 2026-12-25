import argparse, hashlib, json
from collections import Counter
from pathlib import Path

SPLITS = {
    'Mathlib.Data.Option.Basic': 'train',
    'Mathlib.Data.List.Rotate': 'train',
    'Mathlib.Data.Finset.Powerset': 'validation',
    'Mathlib.Order.Interval.Set.Basic': 'test',
}
ORDER = ['train', 'validation', 'test']
KEYS = {'schema','maxDepth','definitionValues','rootRecords','symbols','nodes'}

def canonical(v):
    return json.dumps(v, sort_keys=True, separators=(',', ':'), ensure_ascii=False)

def digest(v):
    return hashlib.sha256(canonical(v).encode()).hexdigest()

def check(g, count):
    assert set(g) == KEYS
    assert g['schema'] == 'lean-proof-state-dag-v1' and g['definitionValues'] is False
    assert len(g['rootRecords']) == count
    assert all(s['value'] is None for s in g['symbols'])
    for root in g['rootRecords']:
        assert set(root) == {'role','expr','universeArity','localBinderCount','orientation'}
        assert root['role'] == 'goal' and 0 <= root['expr'] < len(g['nodes'])
    return digest(g)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('output', type=Path)
    p.add_argument('inputs', nargs='+', type=Path)
    a = p.parse_args()
    rows = {s: [] for s in ORDER}
    modules = Counter()
    for f in a.inputs:
        for line in f.read_text().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            s = SPLITS[r['module']]
            assert r['split'] == s
            assert r['focusedGoalsBefore'] > 0
            assert all(x not in r['theorem'].lower() for x in ('jespers','burnside','skewbrace'))
            b = check(r['before'],r['focusedGoalsBefore'])
            t = check(r['after'],r['focusedGoalsAfter'])
            assert b != t
            rows[s].append((r,b,t))
            modules[r['module']] += 1
    assert set(modules) == set(SPLITS), modules
    a.output.mkdir(parents=True, exist_ok=True)
    prior = set()
    audit = {'inputRowsByModule': dict(modules), 'splits': {},
             'proofValuesExposed': False, 'duplicatesUseRawHashesNotIsomorphism': True}
    side = []
    serial = 0
    for split in ORDER:
        seen, current, conflicts = set(), set(), set()
        kept = []
        counts = Counter()
        for r,b,t in rows[split]:
            nonterminal = {b}
            if r['focusedGoalsAfter'] > 0:
                nonterminal.add(t)
            if (b,t) in seen:
                counts['duplicateTransition'] += 1
                continue
            seen.add((b,t))
            if nonterminal & prior:
                counts['crossSplitStateOverlap'] += 1
                conflicts |= nonterminal & prior
                continue
            current |= nonterminal
            ident = f'e{serial}'
            serial += 1
            kept.append({'id': ident, 'before': r['before'], 'after': r['after']})
            side.append({k:r[k] for k in ('module','split','theorem','tacticKind','span','focusedGoalsBefore','focusedGoalsAfter')} | {'id':ident})
        prior |= current
        audit['splits'][split] = {'input':len(rows[split]),'kept':len(kept),
                                  'uniqueNonTerminalStates':len(current),
                                  'distinctCrossSplitOverlap':len(conflicts), **counts}
        assert kept, f'empty {split}'
        (a.output/f'{split}.jsonl').write_text(''.join(canonical(r)+'\n' for r in kept))
    (a.output/'evaluator-only.jsonl').write_text(''.join(canonical(r)+'\n' for r in side))
    (a.output/'audit.json').write_text(json.dumps(audit,indent=2)+'\n')
    print(json.dumps(audit))

if __name__ == '__main__':
    main()
