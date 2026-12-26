from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations, product, combinations
import json
import random

PRIMES = (2, 3, 5, 7)
MAX_GL = 20000
MAX_RANK = 3
MAX_AMBIENT = 12


def rref(rows, p, n):
    a = [list(v) for v in rows]
    if any(len(v) != n for v in a):
        raise ValueError("invalid row width")
    a = [[x % p for x in v] for v in a]
    k = 0
    for j in range(n):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        inv = pow(a[k][j], -1, p)
        a[k] = [(x * inv) % p for x in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                q = a[i][j]
                a[i] = [(x - q * y) % p for x, y in zip(a[i], a[k])]
        k += 1
        if k == len(a):
            break
    return tuple(tuple(v) for v in a[:k])


def row_mul(v, m, p, width=None):
    if len(v) != len(m):
        raise ValueError("incompatible shapes")
    n = len(m[0]) if m else (0 if width is None else width)
    return tuple(sum(v[i] * m[i][j] for i in range(len(v))) % p for j in range(n))


def gl_size(p, r):
    ans = 1
    for j in range(r):
        ans *= p**r - p**j
    return ans


@lru_cache(maxsize=10)
def all_gl(p, r):
    if p not in PRIMES or not 0 <= r <= MAX_RANK or gl_size(p, r) > MAX_GL:
        raise ValueError("GL enumeration outside pilot bound")
    vectors = tuple(product(range(p), repeat=r))

    def visit(rows, span):
        if len(rows) == r:
            yield rows
            return
        for v in vectors:
            if v not in span:
                nxt = frozenset(tuple((x + c * y) % p for x, y in zip(u, v))
                                for u in span for c in range(p))
                yield from visit(rows + (v,), nxt)

    return tuple(visit((), frozenset({(0,) * r})))


def coordinates(v, basis, p, ambient):
    if len(v) != ambient:
        raise ValueError("invalid vector width")
    v = tuple(x % p for x in v)
    pivots = [next(j for j, x in enumerate(row) if x) for row in basis]
    c = tuple(v[i] for i in pivots)
    if row_mul(c, basis, p, ambient) != v:
        raise ValueError("vector outside core")
    return c


def invert(g, p):
    r = len(g)
    a = rref([tuple(row) + tuple(int(i == j) for j in range(r))
              for i, row in enumerate(g)], p, 2 * r)
    if len(a) != r or any(row[:r] != tuple(int(i == j) for j in range(r))
                          for i, row in enumerate(a)):
        raise ValueError("singular matrix")
    return tuple(row[r:] for row in a)


@dataclass(frozen=True)
class Form:
    key: tuple
    p: int
    ambient: int
    basis: tuple
    to_canonical: tuple

    def forward(self, v):
        return row_mul(coordinates(v, self.basis, self.p, self.ambient),
                       self.to_canonical, self.p)

    def backward(self, v):
        c = row_mul(v, invert(self.to_canonical, self.p), self.p)
        return row_mul(c, self.basis, self.p, self.ambient)


def canonical_pointed(p, ambient_dimension, labels, point):
    if p not in PRIMES or not 0 <= ambient_dimension <= MAX_AMBIENT:
        raise ValueError("field or ambient dimension outside pilot bound")
    labels = tuple(tuple(tuple(v) for v in space) for space in labels)
    if len(labels) > 16 or sum(map(len, labels)) > 128:
        raise ValueError("presentation outside pilot bound")
    point = tuple(point)
    d = ambient_dimension
    if len(point) != d:
        raise ValueError("invalid point width")
    basis_labels = tuple(rref(space, p, d) for space in labels)
    b = rref([v for space in basis_labels for v in space] + [point], p, d)
    r = len(b)
    gs = all_gl(p, r)
    coords = tuple(tuple(coordinates(v, b, p, d) for v in space)
                   for space in basis_labels)
    u = coordinates(point, b, p, d)
    best = None
    best_g = None
    for g in gs:
        key = (tuple(rref([row_mul(v, g, p) for v in space], p, r)
                     for space in coords), row_mul(u, g, p))
        if best is None or key < best:
            best, best_g = key, g
    return Form((p, r, *best), p, d, b, best_g)


def transfer(source, target, v):
    if source.key != target.key:
        raise ValueError("distinct canonical classes")
    return target.backward(source.forward(v))


def span(rows, p, n):
    b = rref(rows, p, n)
    return frozenset(row_mul(v, b, p, n)
                     for v in product(range(p), repeat=len(b)))


def evaluate(term, spaces, p, ambient):
    if isinstance(term, int):
        return spaces[term]
    op, a, b = term
    a, b = evaluate(a, spaces, p, ambient), evaluate(b, spaces, p, ambient)
    if op == "meet":
        return a & b
    if op == "join":
        return span(a | b, p, ambient)
    raise ValueError("unknown operation")


def verify_map(form_a, form_b, labels_a, labels_b, point_a, point_b):
    p = form_a.p
    a = [span(s, p, form_a.ambient) for s in labels_a]
    b = [span(s, p, form_b.ambient) for s in labels_b]
    return (transfer(form_a, form_b, point_a) == point_b
            and all({transfer(form_a, form_b, v) for v in x} == y
                    for x, y in zip(a, b)))


def self_test():
    rng = random.Random(1729)
    checks = {"basis_change": 0, "redundant_generators": 0, "pointed_transfers": 0,
              "direct_term_transfers": 0, "redundant_term_presentations": 0,
              "term_membership_transfers": 0, "term_inequality_transfers": 0}
    p = 2
    labels = (((1, 0, 0),), ((0, 1, 0),), ((1, 1, 0), (0, 0, 1)))
    point = (1, 1, 0)
    base = canonical_pointed(p, 3, labels, point)
    a = tuple(span(s, p, 3) for s in labels)
    terms = [0, 1, 2]
    terms += [(op, i, j) for op in ("meet", "join") for i in range(3) for j in range(3)]
    terms += [(op, i, (other, j, k)) for op in ("meet", "join")
              for other in ("meet", "join") for i in range(3)
              for j in range(3) for k in range(3)]
    sem_a = [evaluate(t, a, p, 3) for t in terms]
    expected_ineq = [x <= y for x in sem_a for y in sem_a]
    for g in all_gl(p, 3):
        far_labels = tuple(tuple(row_mul(v, g, p) + (0,) for v in s) for s in labels)
        far_point = row_mul(point, g, p) + (0,)
        plain = canonical_pointed(p, 4, far_labels, far_point)
        assert base.key == plain.key
        checks["basis_change"] += 1
        redundant = tuple(s + tuple(reversed(s)) + ((0,) * 4,) +
                          (tuple(sum(v[j] for v in s) % p for j in range(4)),)
                          for s in far_labels)
        # Exact classification uses spans, not the presentation (row order, repetitions, generators).
        f = canonical_pointed(p, 4, redundant, far_point)
        assert f.key == plain.key
        checks["redundant_generators"] += 1
        assert verify_map(base, f, labels, redundant, point, far_point)
        checks["pointed_transfers"] += 1
        b = tuple(span(s, p, 4) for s in redundant)
        sem_b = [evaluate(t, b, p, 4) for t in terms]
        for t, x, y in zip(terms, sem_a, sem_b):
            assert {transfer(base, f, v) for v in x} == y
            checks["direct_term_transfers"] += 1
            r = ("join", t, t) if rng.randrange(2) else ("meet", t, t)
            assert evaluate(r, b, p, 4) == y
            checks["redundant_term_presentations"] += 1
            assert (point in x) == (far_point in y)
            checks["term_membership_transfers"] += 1
        assert expected_ineq == [x <= y for x in sem_b for y in sem_b]
        checks["term_inequality_transfers"] += len(expected_ineq)

    p = 5
    lines = tuple((((x, 1),) if x < p else ((1, 0),)) for x in range(p + 1))
    orbit_counts = {}
    for q in permutations(lines, 4):
        k = canonical_pointed(p, 2, q, (0, 0)).key
        orbit_counts[k] = orbit_counts.get(k, 0) + 1
    assert sorted(orbit_counts.values()) == [120] * 3

    dims = set()
    for q in permutations(lines, 4):
        dims.add(tuple(len(rref([v for i in j for v in q[i]], p, 2))
                       for k in range(1, 5) for j in combinations(range(4), k)))
    assert len(dims) == 1

    source = canonical_pointed(5, 2, (lines[5], lines[0], lines[1], lines[2]), (0, 0))
    target = canonical_pointed(5, 2, (lines[5], lines[0], lines[1], lines[3]), (0, 0))
    assert source.key != target.key
    rejected = False
    try:
        transfer(source, target, (1, 0))
    except ValueError:
        rejected = True
    assert rejected

    a0 = canonical_pointed(2, 0, ((), ()), ())
    b0 = canonical_pointed(2, 2, (((0, 0),), ()), (0, 0))
    assert a0.key == b0.key and transfer(a0, b0, ()) == (0, 0)
    try:
        canonical_pointed(5, 3, (((1, 0, 0), (0, 1, 0), (0, 0, 1)),), (0, 0, 0))
    except ValueError:
        checks["size_bound_rejected"] = 1
    else:
        raise AssertionError("GL bound ignored")
    checks.update({"gl_3_2": len(all_gl(2, 3)), "gl_2_5": len(all_gl(5, 2)),
                   "terms": len(terms), "cross_ratio_presentations": sum(orbit_counts.values()),
                   "cross_ratio_classes": len(orbit_counts), "class_sizes": sorted(orbit_counts.values()),
                   "distinct_rank_profiles": len(dims), "negative_transfer_rejected": rejected})
    return checks


if __name__ == "__main__":
    print(json.dumps(self_test(), indent=2, sort_keys=True))

