import argparse, hashlib, json
from collections import Counter
from pathlib import Path

COHORT = json.loads(Path(__file__).with_name('cohort.json').read_text())
SPLITS = {m['module']: m['split'] for m in COHORT['modules']}
ORDER = ['train', 'validation']
assert {m['family'] for m in COHORT['modules'] if m['split'] == 'train'}.isdisjoint(
    {m['family'] for m in COHORT['modules'] if m['split'] == 'validation'})
assert not set(COHORT['reserveNotExecuted'] + COHORT['priorExcludedModules']) & set(SPLITS)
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

def load_jsonl(f):
    return [json.loads(line) for line in f.read_text().splitlines() if line.strip()]

def write_jsonl(f, records):
    f.write_text(''.join(canonical(r)+'\n' for r in records))

def contiguous(a, b):
    return (
        a['accepted'] and b['accepted'] and a['blockId'] is not None
        and a['module'] == b['module'] and a['theorem'] == b['theorem']
        and a['blockId'] == b['blockId']
        and b['eventOrdinal'] == a['eventOrdinal'] + 1
        and a['sourceEnd'] is not None and b['sourceStart'] is not None
        and a['sourceEnd'] <= b['sourceStart']
        and a['afterGoalIds'] == b['beforeGoalIds']
        and a['afterGraphHash'] == b['beforeGraphHash']
    )

def audit_paths(events, blocks):
    groups = {}
    for e in events:
        key = (e['module'],e['blockId'],e['theorem'])
        groups.setdefault(key,[]).append(e)
    paths, complete = [], 0
    for key, group in groups.items():
        group.sort(key=lambda e:e['eventOrdinal'])
        local_paths, path = [], []
        for e in group:
            if not e['accepted']:
                if path:
                    local_paths.append(path)
                    path = []
                continue
            if path and not contiguous(path[-1],e):
                local_paths.append(path)
                path = []
            path.append(e)
        if path:
            local_paths.append(path)
        paths.extend(local_paths)
        block = blocks.get((key[0],key[1]))
        if (block is not None and block['theorem'] == key[2] and len(local_paths)==1
            and len(local_paths[0])==len(group)
            and local_paths[0][0]['beforeGoalIds']==block['beforeGoalIds']
            and local_paths[0][-1]['afterGoalIds']==block['afterGoalIds']
            and block['sourceStart'] is not None and block['sourceEnd'] is not None
            and local_paths[0][0]['sourceStart'] is not None
            and local_paths[0][-1]['sourceEnd'] is not None
            and block['sourceStart'] <= local_paths[0][0]['sourceStart']
            and local_paths[0][-1]['sourceEnd'] <= block['sourceEnd']):
            complete += 1
    lengths = Counter(map(len,paths))
    internal_lengths = Counter(sum(bool(e['afterGoalIds']) for e in p) for p in paths)
    assert all(all(e['afterGoalIds'] for e in p[:-1]) for p in paths)
    windows = {size:sum(max(0,n-size+1)*freq for n,freq in internal_lengths.items()) for size in (2,3,4,5)}
    return {
        'contiguousFocusedPaths': len(paths),
        'pathLengthHistogram': dict(sorted(lengths.items())),
        'multiStepPaths': sum(n for size,n in lengths.items() if size>=2),
        'nonterminalPathLengthHistogram': dict(sorted(internal_lengths.items())),
        'nonterminalWindows': windows,
        'nonterminalPathsAtLeastFourSteps': sum(freq for n,freq in internal_lengths.items() if n>=4),
        'maxSteps': max(lengths,default=0),
        'focusedClosedPaths': sum(not p[-1]['afterGoalIds'] for p in paths),
        'completeObservedFocusedBlockChains': complete,
        'fullTheoremProofClaim': False,
    }

def package_events(split, rows, all_events, output):
    records = [e for e in all_events if e['split']==split]
    blocks, by_event = {}, {}
    for e in records:
        assert SPLITS[e['module']]==split
        if e['kind']=='block':
            key=(e['module'],e['blockId'])
            assert e['blockId'] is not None and key not in blocks
            blocks[key]=e
        else:
            assert e['kind']=='event'
            key=(e['module'],e['eventOrdinal'])
            assert e['eventOrdinal'] is not None and key not in by_event
            by_event[key]=e
    accepted = {}
    for r,b,t in rows:
        key=(r['module'],r['eventOrdinal'])
        assert key in by_event and key not in accepted
        e=by_event[key]
        assert r['theorem']==e['theorem'] and r['blockId']==e['blockId']
        assert len(e['beforeGoalIds'])==r['focusedGoalsBefore']
        assert len(e['afterGoalIds'])==r['focusedGoalsAfter']
        accepted[key]=(r,b,t)
    for mod in {e['module'] for e in by_event.values()}:
        ordinals=sorted(e['eventOrdinal'] for e in by_event.values() if e['module']==mod)
        assert ordinals==list(range(len(ordinals)))
    trace, metadata = [], list(blocks.values())
    for key,e in sorted(by_event.items()):
        ident=f"{e['module']}:{e['eventOrdinal']}"
        # IDs in evaluator sidecar may contain module names; model-facing IDs are opaque hashes.
        ident=hashlib.sha256(ident.encode()).hexdigest()
        m=dict(e,id=ident,accepted=key in accepted)
        if key in accepted:
            r,b,t=accepted[key]
            m.update(beforeGraphHash=b,afterGraphHash=t)
            trace.append({'id':ident,'before':r['before'],'after':r['after']})
        metadata.append(m)
    write_jsonl(output/f'trace-{split}.jsonl',trace)
    write_jsonl(output/f'evaluator-events-{split}.jsonl',metadata)
    summary={'observedEvents':len(by_event),'observedBlocks':len(blocks),
             'acceptedRawEvents':len(accepted),'barriers':len(by_event)-len(accepted)}
    if split in ORDER:
        summary.update(audit_paths([m for m in metadata if m['kind']=='event'],blocks))
    return summary

def main():
    p = argparse.ArgumentParser()
    p.add_argument('output', type=Path)
    p.add_argument('inputs', nargs='+', type=Path)
    p.add_argument('--failed-modules', type=Path, required=True)
    a = p.parse_args()
    failed = set(a.failed_modules.read_text().splitlines())
    assert failed <= set(SPLITS)
    rows = {s: [] for s in ORDER}
    modules = Counter()
    all_events = []
    for f in a.inputs:
        all_events.extend(load_jsonl(f.with_name(f.name + '.events')))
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
    assert set(modules).isdisjoint(failed)
    assert set(modules) | failed == set(SPLITS), (modules, failed)
    a.output.mkdir(parents=True, exist_ok=True)
    prior = set()
    audit = {'cohort':COHORT, 'inputRowsByModule': dict(modules), 'splits': {},
             'failedModules': sorted(failed), 'proofValuesExposed': False, 'duplicatesUseRawHashesNotIsomorphism': True}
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
    audit['trajectoryEvents'] = {split: package_events(split, rows[split], all_events, a.output) for split in ORDER}
    (a.output/'evaluator-only.jsonl').write_text(''.join(canonical(r)+'\n' for r in side))
    (a.output/'audit.json').write_text(json.dumps(audit,indent=2)+'\n')
    print(json.dumps(audit))

if __name__ == '__main__':
    main()
