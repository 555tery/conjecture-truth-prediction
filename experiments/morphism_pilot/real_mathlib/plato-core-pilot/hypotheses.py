import itertools
import math


def prime_field(p):
    if not isinstance(p, int) or p < 2 or any(p % k == 0 for k in range(2, math.isqrt(p) + 1)):
        raise ValueError('p must be prime')
    return p


def labels(t):
    if t[0] == 'v':
        return [t[1]]
    if t[0] not in ('j', 'm'):
        raise ValueError('unknown term constructor')
    return labels(t[1]) + labels(t[2])


def dual(t):
    if t[0] == 'v':
        return t
    return ('m' if t[0] == 'j' else 'j', dual(t[1]), dual(t[2]))


def closure(xs, ys, hypotheses=()):
    hypotheses = tuple(hypotheses)
    variables = list(dict.fromkeys([*xs, *ys, *itertools.chain.from_iterable(hypotheses)]))
    reach = {a: {a} for a in variables}
    for a, b in hypotheses:
        reach[a].add(b)
    for k in variables:
        for a in variables:
            if k in reach[a]:
                reach[a].update(reach[k])
    return reach


def support(x, y, hypotheses=()):
    xs, ys = labels(x), labels(y)
    reach = closure(xs, ys, hypotheses)
    return [(i, j) for i, a in enumerate(xs) for j, b in enumerate(ys) if b in reach[a]]


def route_bank(t, *, full=False):
    def walk(t, start):
        if t[0] == 'v':
            return [frozenset([start])], start + 1
        a, cut = walk(t[1], start)
        b, end = walk(t[2], cut)
        if t[0] == 'j':
            return a + b, end
        if t[0] != 'm':
            raise ValueError('unknown term constructor')
        if full:
            return [u | v for u in a for v in b], end
        return [u | b[0] for u in a] + [a[0] | v for v in b[1:]], end
    return walk(t, 0)[0]


def rref(rows, n, p):
    a = [[c % p for c in r] for r in rows]
    if any(len(r) != n for r in a):
        raise ValueError('vector dimension mismatch')
    k = 0
    for col in range(n):
        i = next((i for i in range(k, len(a)) if a[i][col]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        v = pow(a[k][col], -1, p)
        a[k] = [(v * z) % p for z in a[k]]
        for j in range(len(a)):
            if j != k and a[j][col]:
                v = a[j][col]
                a[j] = [(z - v * w) % p for z, w in zip(a[j], a[k])]
        k += 1
        if k == len(a):
            break
    return tuple(tuple(r) for r in a[:k])


def contains(space, vector, n, p):
    return len(rref([*space, vector], n, p)) == len(space)


def is_subspace(a, b, n, p):
    return all(contains(b, v, n, p) for v in a)


def orthogonal(space, n, p):
    basis = rref(space, n, p)
    pivots = [next(i for i, c in enumerate(r) if c) for r in basis]
    vectors = []
    for j in range(n):
        if j in pivots:
            continue
        v = [0] * n
        v[j] = 1
        for i, r in zip(pivots, basis):
            v[i] = (-r[j]) % p
        vectors.append(v)
    return rref(vectors, n, p)


def eval_space(t, values, n, p):
    if t[0] == 'v':
        return values[t[1]]
    a, b = [eval_space(s, values, n, p) for s in t[1:]]
    if t[0] == 'j':
        return rref([*a, *b], n, p)
    if t[0] != 'm':
        raise ValueError('unknown term constructor')
    return orthogonal(rref([*orthogonal(a, n, p), *orthogonal(b, n, p)], n, p), n, p)


def canonical_model(x, y, p=2, hypotheses=(), *, full=False):
    p = prime_field(p)
    assumptions = tuple(hypotheses)
    xs, ys = labels(x), labels(y)
    reach = closure(xs, ys, assumptions)
    bank = route_bank(x, full=full)
    n = len(bank)
    e = [tuple(int(i in s) for s in bank) for i in range(len(xs))]
    values = {a: rref([e[i] for i, b in enumerate(xs) if a in reach[b]], n, p) for a in reach}
    lhs = eval_space(x, values, n, p)
    rhs = eval_space(y, values, n, p)
    one = (1,) * n
    if not contains(lhs, one, n, p):
        raise AssertionError('canonical source witness does not belong to source')
    if any(not is_subspace(values[a], values[b], n, p) for a, b in assumptions):
        raise AssertionError('canonical valuation violates a premise')
    return {'p': p, 'dimension': n, 'values': values, 'vector': one,
            'refutes': not contains(rhs, one, n, p), 'source_space': lhs, 'target_space': rhs}


def make_countermodel(x, y, p=2, hypotheses=(), *, full=False):
    model = canonical_model(x, y, p, hypotheses, full=full)
    return model if model['refutes'] else None


def verify_countermodel(x, y, model, hypotheses=()):
    p, n = prime_field(model['p']), model['dimension']
    values = {a: rref(b, n, p) for a, b in model['values'].items()}
    vector = tuple(model['vector'])
    if n < 1 or len(vector) != n:
        return False
    try:
        return (all(is_subspace(values[a], values[b], n, p) for a, b in hypotheses)
                and contains(eval_space(x, values, n, p), vector, n, p)
                and not contains(eval_space(y, values, n, p), vector, n, p))
    except KeyError:
        return False


def small_subspaces(n, p):
    p = prime_field(p)
    vectors = list(itertools.product(range(p), repeat=n))[1:]
    known = {()}
    agenda = [()]
    while agenda:
        b = agenda.pop()
        for v in vectors:
            c = rref([*b, v], n, p)
            if c not in known:
                known.add(c)
                agenda.append(c)
    return sorted(known)


def explicit_vectors(basis, n, p):
    return frozenset(tuple(sum(c * v[i] for c, v in zip(cs, basis)) % p for i in range(n))
                     for cs in itertools.product(range(p), repeat=len(basis)))


def eval_explicit(t, values, p):
    if t[0] == 'v':
        return values[t[1]]
    a, b = [eval_explicit(s, values, p) for s in t[1:]]
    if t[0] == 'm':
        return a & b
    if t[0] != 'j':
        raise ValueError('unknown term constructor')
    return frozenset(tuple((i + j) % p for i, j in zip(v, w)) for v in a for w in b)


def brute_refutes(x, y, p=2, n=2, hypotheses=()):
    hypotheses = tuple(hypotheses)
    spaces = [explicit_vectors(b, n, p) for b in small_subspaces(n, p)]
    variables = list(closure(labels(x), labels(y), hypotheses))
    for ss in itertools.product(spaces, repeat=len(variables)):
        values = dict(zip(variables, ss))
        if not all(values[a] <= values[b] for a, b in hypotheses):
            continue
        if not eval_explicit(x, values, p) <= eval_explicit(y, values, p):
            return True
    return False
