import json
import sys
from pathlib import Path


def render(term, labels, path=()):
    if not isinstance(term, list) or not term:
        raise ValueError('invalid expression')
    if term[0] == 'v' and len(term) == 2:
        label = json.dumps(term[1], sort_keys=True, ensure_ascii=False)
        ident = labels.setdefault(label, len(labels))
        return f'(Expr.var {ident})', [(path, ident)]
    if term[0] in ('j', 'm') and len(term) == 3:
        left, ls = render(term[1], labels, path + (False,))
        right, rs = render(term[2], labels, path + (True,))
        op = 'join' if term[0] == 'j' else 'meet'
        return f'(Expr.{op} {left} {right})', ls + rs
    raise ValueError('invalid expression')


def path_pattern(path):
    return '[' + ', '.join('true' if b else 'false' for b in path) + ']'


def case_source(case, index):
    labels = {}
    x, xp = render(case['x'], labels)
    y, yp = render(case['y'], labels)
    p = case.get('p')
    if p is not None and (type(p) is not int or p < 2):
        raise ValueError('invalid modulus')
    typ = 'ℤ' if p is None else f'(ZMod {p})'
    matrix = case['matrix']
    if len(matrix) != len(xp) or any(len(row) != len(yp) for row in matrix):
        raise ValueError('wrong matrix dimensions')
    result = [f'namespace Case_{index}', f'def leftExpr : Expr := {x}', f'def rightExpr : Expr := {y}', f'def table : Table {typ}']
    for (row, (r, a)) in zip(matrix, xp):
        for (c, (q, b)) in zip(row, yp):
            if type(c) is not int:
                raise ValueError('noninteger coefficient')
            if p is not None:
                c %= p
            if c != 0:
                if a != b:
                    raise ValueError('invalid support')
                result.append(f'  | {path_pattern(r)}, {path_pattern(q)} => {c}')
    result.extend(['  | _, _ => 0', 'set_option maxRecDepth 8000 in', 'set_option maxHeartbeats 1500000 in', 'theorem certified : Cert leftExpr rightExpr table :=', '  from_basis (by decide +kernel) (by decide +kernel)'])
    if p is None:
        result.extend(['theorem valid (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]', '    (v : Nat → Submodule R M) : eval v leftExpr ≤ eval v rightExpr :=', '  (certified.change (Int.castRingHom R)).sound v'])
    else:
        result.extend([f'theorem valid (M : Type*) [AddCommGroup M] [Module {typ} M]', f'    (v : Nat → Submodule {typ} M) : eval v leftExpr ≤ eval v rightExpr :=', '  certified.sound v'])
    result.extend(['#print axioms certified', '#print axioms valid', f'end Case_{index}', ''])
    return '\n'.join(result)


def generate(cases):
    if not isinstance(cases, list) or not cases:
        raise ValueError('expected nonempty list')
    return '\n'.join(['import Universal', 'import Mathlib.Data.ZMod.Basic', 'namespace ProofDynamics.LatticeProof.LinearKey.Generated', *[case_source(case, i) for i, case in enumerate(cases)], 'end ProofDynamics.LatticeProof.LinearKey.Generated', ''])


if __name__ == '__main__':
    data = json.loads(Path(sys.argv[1]).read_text())
    print(generate(data), end='')
