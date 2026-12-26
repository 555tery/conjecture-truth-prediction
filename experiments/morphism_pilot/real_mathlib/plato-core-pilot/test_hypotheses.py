import itertools
import random
from functools import lru_cache

import certificate as cert
import hypotheses as hyp


v = lambda a: ('v', a)
m = lambda a, b: ('m', a, b)
j = lambda a, b: ('j', a, b)


def check_pair(x, y, p, assumptions=()):
    z = cert.solve(x, y, p, relation=assumptions)
    model = hyp.canonical_model(x, y, p, assumptions)
    full_model = hyp.canonical_model(x, y, p, assumptions, full=True)
    assert cert.support(x, y, assumptions) == hyp.support(x, y, assumptions)
    assert model['refutes'] == full_model['refutes'] == (not z['ok']), (x, y, p, assumptions)
    reverse = tuple((b, a) for a, b in assumptions)
    dual_x, dual_y = hyp.dual(y), hyp.dual(x)
    assert hyp.canonical_model(dual_x, dual_y, p, reverse)['refutes'] == model['refutes']
    if z['ok']:
        assert cert.verify(x, y, z['matrix'], p, full=True, relation=assumptions)
        transpose = list(map(list, zip(*z['matrix'])))
        assert cert.verify(dual_x, dual_y, transpose, p, full=True, relation=reverse)
    else:
        assert hyp.verify_countermodel(x, y, model, assumptions)
        assert hyp.verify_countermodel(x, y, full_model, assumptions)
        n = model['dimension']
        if p ** n <= 256:
            vals = {a: hyp.explicit_vectors(b, n, p) for a, b in model['values'].items()}
            assert all(vals[a] <= vals[b] for a, b in assumptions)
            assert model['vector'] in hyp.eval_explicit(x, vals, p)
            assert model['vector'] not in hyp.eval_explicit(y, vals, p)
    return model['refutes'], model['dimension']


def main():
    a, b, c, d = map(v, 'abcd')
    for p in (2, 3, 5):
        assert not check_pair(a, c, p, [('a', 'hidden'), ('hidden', 'c')])[0]
        assert check_pair(c, a, p, [('a', 'hidden'), ('hidden', 'c')])[0]
        assert not check_pair(a, b, p, [('a', 'b'), ('b', 'a')])[0]
        assert check_pair(a, b, p, [])[0]
        assert not check_pair(m(a, j(b, c)), j(b, m(j(a, b), c)), p)[0]
        assert check_pair(m(a, j(b, c)), j(b, m(a, c)), p)[0]
        assert check_pair(m(j(a,b),j(c,d)), j(m(j(a,c),j(b,d)),m(j(a,d),j(b,c))), p)[0] == (p != 2)

    lattice_pairs = 0
    for p, n, expected in ((2, 1, 2), (2, 2, 5), (2, 3, 16), (3, 2, 6), (5, 2, 8)):
        bases = hyp.small_subspaces(n, p)
        assert len(bases) == expected, (p, n, len(bases), expected)
        sets = {b: hyp.explicit_vectors(b, n, p) for b in bases}
        for A, B in itertools.product(bases, repeat=2):
            value = {'a': A, 'b': B}
            explicit = {'a': sets[A], 'b': sets[B]}
            for t in (m(a,b), j(a,b)):
                assert hyp.explicit_vectors(hyp.eval_space(t, value, n, p), n, p) == hyp.eval_explicit(t, explicit, p)
            lattice_pairs += 1
    print(f'PASS: {lattice_pairs} exhaustive subspace-pair operation checks')

    hyp.small_subspaces = lru_cache(maxsize=None)(hyp.small_subspaces)
    terms = [a, b] + [op(x, y) for op in (m, j) for x, y in itertools.product((a, b), repeat=2)]
    exhaustive = positive = negative = 0
    for p in (2, 3):
        for mask in range(4):
            assumptions = [h for i, h in enumerate([('a','b'), ('b','a')]) if mask >> i & 1]
            for x, y in itertools.product(terms, repeat=2):
                miss, n = check_pair(x, y, p, assumptions)
                assert n <= 2
                assert hyp.brute_refutes(x, y, p, 2, assumptions) == miss
                exhaustive += 1
                negative += miss
                positive += not miss
    print(f'PASS: {exhaustive} exhaustive conditional formula-pairs/fields; {positive} positive, {negative} explicit refutations; full valuation enumeration in dimension 2 agrees')

    rng = random.Random(80227)
    alphabet = (0, 1, 2, 3)
    def term(n):
        if n == 1:
            return v(rng.randrange(3))
        k = rng.randrange(1, n)
        return rng.choice((m, j))(term(k), term(n-k))
    positive = negative = 0
    for _ in range(400):
        x,y = term(rng.randrange(1, 8)), term(rng.randrange(1, 8))
        assumptions = [(a,b) for a,b in itertools.product(alphabet, repeat=2) if a != b and rng.random() < 0.19]
        for p in (2,3,5):
            miss, n = check_pair(x,y,p,assumptions)
            negative += miss
            positive += not miss
    print(f'PASS: {positive+negative} random seeded conditional field-pairs incl. hidden variables; {positive} positive, {negative} explicit refutations; reverse premises and transpose checked')


if __name__ == '__main__':
    main()
