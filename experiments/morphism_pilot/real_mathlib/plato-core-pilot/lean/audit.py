import json
import re
import sys
from pathlib import Path

FILES = ('LatticeCalculus', 'LatticeMachine', 'DualKey', 'Routes', 'MatrixKey', 'RouteBasis', 'Universal', 'Generated')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
cases = json.loads(Path(sys.argv[1]).read_text())
expected = []
for name in FILES:
    expected.extend(re.findall(r'^#print axioms (\S+)', Path(name + '.lean').read_text(), re.M))
log = Path('audit.log').read_text()
records = []
for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
    axioms = {x.strip() for x in (m.group(2) or '').split(',') if x.strip()}
    if not axioms <= ALLOWED:
        raise ValueError((m.group(1), sorted(axioms)))
    records.append(m.group(1))
if len(records) != len(expected):
    raise ValueError(('wrong audit count', len(records), len(expected)))
remaining = list(records)
for name in sorted(expected, key=len, reverse=True):
    j = next((i for i, q in enumerate(remaining) if q == name or q.endswith('.' + name)), None)
    if j is None:
        raise ValueError(('missing axiom record', name))
    remaining.pop(j)
for i in range(len(cases)):
    for key in ('certified', 'valid'):
        if sum(q.endswith(f'.Generated.Case_{i}.{key}') for q in records) != 1:
            raise ValueError(('missing generated declaration', i, key))
print(f'Checked {len(records)} declaration axiom records, including {len(cases)} matrix certificates and semantic law theorems.')
