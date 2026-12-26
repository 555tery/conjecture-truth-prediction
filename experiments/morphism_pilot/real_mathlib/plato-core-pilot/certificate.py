from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt


def labels(t):
    if t[0] == 'v':
        if len(t) != 2:
            raise ValueError('invalid variable')
        return [t[1]]
    if t[0] not in ('j', 'm') or len(t) != 3:
        raise ValueError('invalid term')
    return labels(t[1]) + labels(t[2])


def dual(t):
    if t[0] == 'v':
        return tuple(t)
    return ('m' if t[0] == 'j' else 'j', dual(t[1]), dual(t[2]))


def _routes(t, offset, compact):
    if t[0] == 'v':
        return [frozenset([offset])], offset + 1
    a, n = _routes(t[1], offset, compact)
    b, end = _routes(t[2], n, compact)
    if t[0] == 'j':
        return a + b, end
    if compact:
        return [a[0] | b[0]] + [i | b[0] for i in a[1:]] + [a[0] | j for j in b[1:]], end
    return [i | j for i, j in product(a, b)], end


def compact_routes(t):
    return _routes(t, 0, True)[0]


def routes(t):
    return _routes(t, 0, False)[0]


def support(x, y, relation=None):
    lx, ly = labels(x), labels(y)
    rel = set(relation or ())
    alphabet = set(lx + ly) | set(v for pair in rel for v in pair)
    rel |= {(v, v) for v in alphabet}
    for v in alphabet:
        pred = {u for u in alphabet if (u, v) in rel}
        succ = {w for w in alphabet if (v, w) in rel}
        rel |= set(product(pred, succ))
    return [(i, j) for i, a in enumerate(lx) for j, b in enumerate(ly) if (a, b) in rel]


@lru_cache(maxsize=64)
def _field(p):
    if p is None:
        return Fraction, lambda x: 1 / x
    if not isinstance(p, int) or p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError('p must be prime or None for Q')
    def norm(x):
        if isinstance(x, int):
            return x % p
        r = Fraction(x)
        return (r.numerator * pow(r.denominator, -1, p)) % p
    return norm, lambda x: pow(x, -1, p)


def system(x, y, *, full=False, relation=None):
    s = support(x, y, relation)
    fn = routes if full else compact_routes
    rs = fn(x)
    rt = fn(dual(y))
    rows = [[int(i in a and j in b) for i, j in s] for a, b in product(rs, rt)]
    return s, rows


def verify(x, y, matrix, p=2, *, full=False, relation=None):
    norm, _ = _field(p)
    lx, ly = labels(x), labels(y)
    if len(matrix) != len(lx) or any(len(row) != len(ly) for row in matrix):
        return False
    s, rows = system(x, y, full=full, relation=relation)
    permitted = set(s)
    if any(norm(a) != 0 for i, row in enumerate(matrix) for j, a in enumerate(row) if (i, j) not in permitted):
        return False
    v = [norm(matrix[i][j]) for i, j in s]
    return all(norm(sum(a * b for a, b in zip(row, v))) == 1 for row in rows)


def verify_witness(x, y, witness, p=2, *, full=False, relation=None):
    norm, _ = _field(p)
    s, rows = system(x, y, full=full, relation=relation)
    if len(witness) != len(rows):
        return False
    w = [norm(a) for a in witness]
    return norm(sum(w)) != 0 and all(norm(sum(a * row[k] for a, row in zip(w, rows))) == 0 for k in range(len(s)))


def _eliminate(rows, width, p):
    norm, inv = _field(p)
    a = [[norm(x) for x in row + [1]] for row in rows]
    provenance = [{i: norm(1)} for i in range(len(a))]
    pivots = []
    r = 0

    def scale(i, scalar):
        a[i] = [norm(v * scalar) for v in a[i]]
        provenance[i] = {k: norm(v * scalar) for k, v in provenance[i].items()}

    def subtract(i, j, scalar):
        a[i] = [norm(u - scalar * v) for u, v in zip(a[i], a[j])]
        for k, v in provenance[j].items():
            w = norm(provenance[i].get(k, 0) - scalar * v)
            if w:
                provenance[i][k] = w
            else:
                provenance[i].pop(k, None)

    for c in range(width):
        idx = next((i for i in range(r, len(a)) if a[i][c]), None)
        if idx is None:
            continue
        a[r], a[idx] = a[idx], a[r]
        provenance[r], provenance[idx] = provenance[idx], provenance[r]
        scale(r, inv(a[r][c]))
        for i in range(len(a)):
            if i != r and a[i][c]:
                subtract(i, r, a[i][c])
        pivots.append(c)
        r += 1
        if r == len(a):
            break

    for i, row in enumerate(a):
        if not any(row[:-1]) and row[-1]:
            scale(i, inv(row[-1]))
            return None, [provenance[i].get(k, norm(0)) for k in range(len(a))], r

    z = [norm(0)] * width
    for i, c in enumerate(pivots):
        z[c] = a[i][-1]
    return z, None, r


def solve(x, y, p=2, *, full=False, relation=None):
    norm, _ = _field(p)
    if relation is not None:
        relation = tuple(relation)
    s, rows = system(x, y, full=full, relation=relation)
    z, w, rank = _eliminate(rows, len(s), p)
    out = {'ok': z is not None, 'matrix': None, 'witness': w,
           'rank': rank, 'variables': len(s), 'equations': len(rows)}
    if z is None:
        if not verify_witness(x, y, w, p, full=full, relation=relation):
            raise ArithmeticError('invalid inconsistency witness')
    else:
        matrix = [[norm(0) for _ in labels(y)] for _ in labels(x)]
        for (i, j), value in zip(s, z):
            matrix[i][j] = value
        if not verify(x, y, matrix, p, full=full, relation=relation):
            raise ArithmeticError('invalid certificate')
        out['matrix'] = matrix
    return out


def _selftest():
    from random import Random
    v = lambda i: ('v', i)
    j = lambda a, b: ('j', a, b)
    m = lambda a, b: ('m', a, b)
    a, b, c, d = (v(i) for i in ('a', 'b', 'c', 'd'))
    x, y = m(a, j(b, c)), j(b, m(j(a, b), c))
    assert solve(x, y, None)['matrix'] == [[0, 1, 0, 0], [1, 0, -1, 0], [0, 0, 0, 1]]
    f = m(j(a, b), j(c, d))
    g = j(m(j(a, c), j(b, d)), m(j(a, d), j(b, c)))
    z = solve(f, g, 2)
    assert z['ok'] and z['variables'] == 8 and z['rank'] == 8 and z['equations'] == 9
    assert verify(f, g, z['matrix'], 2, full=True)
    for p in (3, 5, None):
        w = solve(f, g, p)
        assert not w['ok'] and verify_witness(f, g, w['witness'], p)
    assert not solve(a, b, 2)['ok']
    assert solve(a, c, 2, relation=[('a','b'), ('b','c')])['ok']
    assert not solve(c, a, 2, relation=[('a','b'), ('b','c')])['ok']
    rng = Random(186)
    def term(n):
        if n == 1:
            return v(rng.randrange(3))
        k = rng.randrange(1, n)
        return (rng.choice(['j', 'm']), term(k), term(n-k))
    num = 0
    for _ in range(300):
        u, t = term(rng.randrange(1, 8)), term(rng.randrange(1, 8))
        for p in (2, 3, 5, None):
            short = solve(u, t, p)
            full = solve(u, t, p, full=True)
            assert short['ok'] == full['ok'] and short['rank'] == full['rank']
            rev = solve(dual(t), dual(u), p)
            assert rev['ok'] == short['ok']
            if short['ok']:
                assert verify(u, t, short['matrix'], p, full=True)
                assert verify(dual(t), dual(u), list(map(list, zip(*short['matrix']))), p, full=True)
            num += 1
    print(f'PASS: {num} random deterministic field/pair cases, compact/full and duality; modular and characteristic controls.')


if __name__ == '__main__':
    _selftest()
