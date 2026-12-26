from random import Random

from certificate import labels, solve, verify
from core import from_term, hom, reduce_core, solve_via_core
from invariant import canonical_pointed


def variable(a):
    return ('v', a)


def join(a, b):
    return ('j', a, b)


def meet(a, b):
    return ('m', a, b)


def main():
    rng = Random(311)

    def term(n):
        if n == 1:
            return variable(rng.choice('ABC'))
        k = rng.randrange(1, n)
        return rng.choice((join, meet))(term(k), term(n-k))

    a, b, c = map(variable, 'ABC')
    valid = [(meet(a, join(b,c)), join(b, meet(join(a,b),c))),
             (a,join(a,a)), (join(a,a),a), (meet(a,a),a),
             (a,meet(a,a)), (meet(a,b),join(a,b))]
    total = positives = capped = 0
    for p in (2,3,5):
        cases = valid + [(term(rng.randrange(1,7)), term(rng.randrange(1,7)))
                         for _ in range(50)]
        for x,y in cases:
            direct = solve(x,y,p=p)
            result = solve_via_core(x,y,p=p,verify_full=True)
            assert direct['ok'] == result['ok'] and result['certified']
            if result['ok']:
                assert result['verified_compact'] and result['verified_full']
                assert verify(x,y,result['matrix'],p=p,full=True)
                positives += 1
            limited = solve_via_core(x,y,p=p,max_checks=0,verify_full=True)
            assert limited['ok'] == direct['ok']
            capped += not limited['certified']
            total += 1
    canon = 0
    for p in (2,3,5):
        for _ in range(10):
            x = term(rng.randrange(1,5))
            y = join(x,x)
            names = sorted(set(labels(x)))
            ax, ay = reduce_core(from_term(x,p,names)), reduce_core(from_term(y,p,names))
            l,r = ax['core'],ay['core']
            assert ax['certified'] and ay['certified']
            assert l.n == r.n and hom(l,r) is not None and hom(r,l) is not None
            if l.n <= 3:
                f = canonical_pointed(p,l.n,tuple(l.labels[q] for q in names),l.v)
                g = canonical_pointed(p,r.n,tuple(r.labels[q] for q in names),r.v)
                assert f.key == g.key
                canon += 1
    a,b,c,d = map(variable,'abcd')
    x = meet(join(a,b),join(c,d))
    y = join(meet(join(a,c),join(b,d)),meet(join(a,d),join(b,c)))
    fano = []
    for p in (2,3,5,7):
        result = solve_via_core(x,y,p=p,verify_full=True)
        assert result['ok'] == solve(x,y,p=p)['ok'] == (p==2)
        fano.append((p,result['ok']))
    print(dict(tested_pairs=total,positive_certificates=positives,
               bounded_uncertified_but_exact=capped,
               duplicate_equivalences=30,canon_equal=canon,fano=fano))


if __name__ == '__main__':
    main()
