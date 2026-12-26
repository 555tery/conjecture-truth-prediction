from dataclasses import dataclass
from itertools import product
from math import isqrt
from operator import index


def _prime(p):
    p = index(p)
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")
    return p


def _vector(v, n, p):
    v = tuple(index(x) % p for x in v)
    if len(v) != n:
        raise ValueError(f"expected vector length {n}")
    return v


def _rref(rows, n, p):
    a = [list(_vector(row, n, p)) for row in rows]
    pivots = []
    r = 0
    for j in range(n):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [x * inv % p for x in a[r]]
        for k in range(len(a)):
            if k != r and a[k][j]:
                c = a[k][j]
                a[k] = [(x - c * y) % p for x, y in zip(a[k], a[r])]
        pivots.append(j)
        r += 1
        if r == len(a):
            break
    return tuple(tuple(row) for row in a[:r]), tuple(pivots)


def _basis(vectors, n, p):
    return _rref(vectors, n, p)[0]


def _solve(rows, rhs, n, p):
    rows = list(rows)
    rhs = list(rhs)
    if len(rows) != len(rhs):
        raise ValueError("row/rhs mismatch")
    a, pivots = _rref([tuple(row) + (y,) for row, y in zip(rows, rhs)], n + 1, p)
    if n in pivots:
        return None
    x = [0] * n
    for row, j in zip(a, pivots):
        x[j] = row[n]
    free = []
    for j in range(n):
        if j in pivots:
            continue
        z = [0] * n
        z[j] = 1
        for row, k in zip(a, pivots):
            z[k] = -row[j] % p
        free.append(tuple(z))
    return tuple(x), tuple(free)


def _annihilator(vectors, n, p):
    return _solve(vectors, [0] * len(vectors), n, p)[1]


def _identity(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def _apply(cols, v, n, p):
    if len(cols) != len(v):
        raise ValueError("map/domain mismatch")
    return tuple(sum(c * col[i] for c, col in zip(v, cols)) % p for i in range(n))


def _compose(a, b, n, p):
    return tuple(_apply(a, col, n, p) for col in b)


def _inverse(cols, p):
    n = len(cols)
    rows = tuple(zip(*cols))
    out = []
    for e in _identity(n):
        solved = _solve(rows, e, n, p)
        if solved is None or solved[1]:
            raise ValueError("noninvertible map")
        out.append(solved[0])
    return tuple(out)


def _flatten(cols):
    return tuple(x for c in cols for x in c)


def _columns(flat, n, m):
    return tuple(tuple(flat[i * m:(i + 1) * m]) for i in range(n))


def _affine_point(base, directions, coeffs, p):
    return tuple((x + sum(c * d[i] for c, d in zip(coeffs, directions))) % p
                 for i, x in enumerate(base))


@dataclass(frozen=True)
class PointedSpace:
    p: int
    n: int
    labels: dict
    v: tuple

    def __post_init__(self):
        p = _prime(self.p)
        n = index(self.n)
        if n < 0:
            raise ValueError("ambient dimension must be nonnegative")
        labels = {a: _basis((_vector(u, n, p) for u in us), n, p)
                  for a, us in self.labels.items()}
        object.__setattr__(self, "p", p)
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "labels", labels)
        object.__setattr__(self, "v", _vector(self.v, n, p))


def _compatible(source, target):
    if source.p != target.p:
        raise ValueError("different prime fields")
    if set(source.labels) != set(target.labels):
        raise ValueError("different label sets; explicitly add missing labels as zero spaces")


def preserves(source, target, cols):
    _compatible(source, target)
    p = source.p
    if len(cols) != source.n:
        return False
    try:
        cols = tuple(_vector(col, target.n, p) for col in cols)
    except (ValueError, TypeError):
        return False
    if _apply(cols, source.v, target.n, p) != target.v:
        return False
    for a, us in source.labels.items():
        ws = target.labels[a]
        images = [_apply(cols, u, target.n, p) for u in us]
        if len(_basis(ws + tuple(images), target.n, p)) != len(ws):
            return False
    return True


def hom_affine(source, target):
    _compatible(source, target)
    p, n, m = source.p, source.n, target.n
    rows = []
    rhs = []
    for a, us in source.labels.items():
        for u in us:
            for alpha in _annihilator(target.labels[a], m, p):
                rows.append(tuple(ui * aj % p for ui in u for aj in alpha))
                rhs.append(0)
    for j in range(m):
        rows.append(tuple(source.v[i] if k == j else 0
                          for i in range(n) for k in range(m)))
        rhs.append(target.v[j])
    result = _solve(rows, rhs, n * m, p)
    if result is None:
        return None
    x, ds = result
    return _columns(x, n, m), tuple(_columns(d, n, m) for d in ds)


def hom(source, target):
    result = hom_affine(source, target)
    if result is None:
        return None
    assert preserves(source, target, result[0])
    return result[0]


def equivalent(left, right):
    return hom(left, right) is not None and hom(right, left) is not None


def _projective_vectors(n, p):
    for j in range(n):
        for suffix in product(range(p), repeat=n - j - 1):
            yield (0,) * j + (1,) + suffix


def _singular(obj, limit):
    p, n = obj.p, obj.n
    base, directions = hom_affine(obj, obj)
    d = len(directions)
    if n == 0:
        return None, True, 0, "empty"
    if not any(obj.v):
        return tuple((0,) * n for _ in range(n)), False, 0, "zero-mark"
    if n == 1 or d == 0:
        return None, True, 0, "unique-or-one-dimensional"
    line_count = (p ** n - 1) // (p - 1) - 1
    affine_count = p ** d
    checks = 0
    if affine_count <= line_count:
        flat, ds = _flatten(base), tuple(_flatten(x) for x in directions)
        for coeffs in product(range(p), repeat=d):
            if checks >= limit:
                return None, False, checks, "affine"
            checks += 1
            g = _columns(_affine_point(flat, ds, coeffs, p), n, n)
            if len(_basis(g, n, p)) < n:
                return g, False, checks, "affine"
        return None, True, checks, "affine"
    for z in _projective_vectors(n, p):
        if len(_basis((obj.v, z), n, p)) == 1:
            continue
        if checks >= limit:
            return None, False, checks, "kernel-lines"
        checks += 1
        y = _apply(base, z, n, p)
        ds = tuple(_apply(g, z, n, p) for g in directions)
        equations = tuple(zip(*ds))
        result = _solve(equations, [-yi for yi in y], d, p)
        if result is not None:
            coeffs = result[0]
            flat = _affine_point(_flatten(base), tuple(_flatten(g) for g in directions),
                                coeffs, p)
            g = _columns(flat, n, n)
            assert not any(_apply(g, z, n, p))
            assert preserves(obj, obj, g)
            return g, False, checks, "kernel-lines"
    return None, True, checks, "kernel-lines"


def _fitting(obj, g):
    p, n = obj.p, obj.n
    if not preserves(obj, obj, g) or len(_basis(g, n, p)) == n:
        raise ValueError("expected singular pointed endomorphism")
    h = g
    for _ in range(n):
        if len(_basis(h, n, p)) == len(_basis(_compose(h, g, n, p), n, p)):
            break
        h = _compose(h, g, n, p)
    im = _basis(h, n, p)
    r = len(im)
    ker = _annihilator(tuple(zip(*h)), n, p)
    change = im + ker
    if len(change) != n:
        raise AssertionError("Fitting decomposition did not stabilize")
    inverse = _inverse(change, p)
    retract = tuple(col[:r] for col in inverse)
    core = PointedSpace(p, r, {a: [_apply(retract, u, r, p) for u in us]
                               for a, us in obj.labels.items()},
                        _apply(retract, obj.v, r, p))
    assert preserves(obj, core, retract)
    assert preserves(core, obj, im)
    assert _compose(retract, im, r, p) == _identity(r)
    return core, im, retract


def reduce_core(obj, max_checks=100000):
    budget = index(max_checks)
    if budget < 0:
        raise ValueError("max_checks must be nonnegative")
    current = obj
    embedding = projection = _identity(obj.n)
    history = [obj.n]
    methods = []
    checks = 0
    while True:
        g, certified, used, method = _singular(current, budget - checks)
        checks += used
        methods.append(method)
        if g is None:
            break
        smaller, inc, ret = _fitting(current, g)
        embedding = _compose(embedding, inc, obj.n, obj.p)
        projection = _compose(ret, projection, smaller.n, obj.p)
        assert smaller.n < current.n
        current = smaller
        history.append(current.n)
    assert preserves(current, obj, embedding)
    assert preserves(obj, current, projection)
    assert _compose(projection, embedding, current.n, obj.p) == _identity(current.n)
    return {"core": current, "certified": certified, "embedding": embedding,
            "projection": projection, "dimension_history": history,
            "checks": checks, "methods": methods}


def from_term(t, p=2, all_labels=None):
    from certificate import compact_routes, labels
    names = tuple(labels(t))
    bank = tuple(compact_routes(t))
    by_label = {name: [] for name in (names if all_labels is None else all_labels)}
    for i, name in enumerate(names):
        if name not in by_label:
            raise ValueError("term contains a label outside all_labels")
        by_label[name].append(tuple(int(i in route) for route in bank))
    return PointedSpace(p, len(bank), by_label, (1,) * len(bank))



def solve_via_core(x, y, p=2, *, max_checks=100000, verify_full=False):
    from certificate import compact_routes, labels, verify
    names_x, names_y = list(labels(x)), list(labels(y))
    names = tuple(dict.fromkeys(names_x + names_y))
    source = from_term(x, p, names)
    target = from_term(y, p, names)
    sx, sy = reduce_core(source, max_checks), reduce_core(target, max_checks)
    f = hom(sy["core"], sx["core"])
    result = {"ok": f is not None, "matrix": None, "source_core": sx, "target_core": sy,
              "certified": sx["certified"] and sy["certified"], "proof_map": None,
              "verified_compact": None, "verified_full": None}
    if f is None:
        return result
    lifted = _compose(sx["embedding"],
                      _compose(f, sy["projection"], sx["core"].n, p),
                      source.n, p)
    assert preserves(target, source, lifted)
    bank_x, bank_y = compact_routes(x), compact_routes(y)
    columns_x = [tuple(int(i in route) for route in bank_x) for i in range(len(names_x))]
    columns_y = [tuple(int(j in route) for route in bank_y) for j in range(len(names_y))]
    matrix = [[0] * len(names_y) for _ in names_x]
    for j, name in enumerate(names_y):
        ids = [i for i, a in enumerate(names_x) if a == name]
        rows = [tuple(columns_x[i][k] for i in ids) for k in range(source.n)]
        w = _apply(lifted, columns_y[j], source.n, p)
        coefficients = _solve(rows, w, len(ids), p)
        if coefficients is None:
            raise AssertionError("label preservation failed to lift occurrence coefficients")
        for i, c in zip(ids, coefficients[0]):
            matrix[i][j] = c
    result.update(matrix=matrix, proof_map=lifted,
                  verified_compact=verify(x, y, matrix, p=p, full=False))
    if not result["verified_compact"]:
        raise AssertionError("lift did not satisfy compact rectangle constraints")
    if verify_full:
        result["verified_full"] = verify(x, y, matrix, p=p, full=True)
        if not result["verified_full"]:
            raise AssertionError("lift did not satisfy full rectangle constraints")
    return result

def _selftest():
    from random import Random
    rng = Random(279105)
    a = PointedSpace(2, 2, {"A": ((1, 0), (0, 1))}, (1, 1))
    b = PointedSpace(2, 1, {"A": ((1,),)}, (1,))
    assert reduce_core(a)["core"].n == 1 and equivalent(reduce_core(a)["core"], b)
    c = PointedSpace(2, 2, {"A": [(1, 0)], "B": [(0, 1)]}, (1, 1))
    assert reduce_core(c)["core"].n == 2 and reduce_core(c)["certified"]
    assert reduce_core(PointedSpace(3, 4, {"A": _identity(4)}, (0,) * 4))["core"].n == 0
    assert not reduce_core(a, max_checks=0)["certified"]
    try:
        PointedSpace(4, 1, {}, (1,))
    except ValueError:
        pass
    else:
        raise AssertionError("composite field order accepted")

    cases = 0
    for p, n in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]:
        for _ in range(20):
            obj = PointedSpace(p, n, {a: [tuple(rng.randrange(p) for _ in range(n))
                                      for _ in range(rng.randrange(n + 1))]
                                     for a in ("A", "B", "C")},
                               tuple(rng.randrange(p) for _ in range(n)))
            exhaustive = set()
            minrank = n
            for flat in product(range(p), repeat=n * n):
                f = _columns(flat, n, n)
                if preserves(obj, obj, f):
                    exhaustive.add(f)
                    if _compose(f, f, n, p) == f:
                        minrank = min(minrank, len(_basis(f, n, p)))
            base, ds = hom_affine(obj, obj)
            listed = {_columns(_affine_point(_flatten(base), tuple(_flatten(f) for f in ds),
                                            cs, p), n, n)
                      for cs in product(range(p), repeat=len(ds))}
            assert exhaustive == listed
            result = reduce_core(obj)
            assert result["certified"] and result["core"].n == minrank
            assert equivalent(obj, result["core"])
            cases += 1
    print(f"PASS: basic tests + {cases} independent exhaustive endomorphism/idempotent comparisons")


if __name__ == "__main__":
    _selftest()
