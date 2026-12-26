"""Fixed-seed finite-field transfer pilot, not a Lean theorem-proving benchmark."""
import argparse
import json
import random
import statistics
import time
from collections import defaultdict

from certificate import compact_routes, dual, labels, solve, verify, verify_witness
from core import from_term, hom, preserves, reduce_core, solve_via_core
from invariant import canonical_pointed, transfer, gl_size

V = lambda a: ("v", a)
J = lambda a,b: ("j", a, b)
M = lambda a,b: ("m", a, b)
SEED = 38421
BUDGET = 200
a,b,c,d,z,w = map(V, "abcdzw")


def alphabet(*terms):
    return sorted(set(sum((labels(t) for t in terms), [])))


def randterm(rng, n, names="abc"):
    if n == 1:
        return V(rng.choice(names))
    k = rng.randrange(1,n)
    return rng.choice((J,M))(randterm(rng,k,names), randterm(rng,n-k,names))


def fold(fn, seq):
    ans = seq[0]
    for e in seq[1:]:
        ans = fn(ans, e)
    return ans


def cases():
    rng = random.Random(SEED)
    f = M(J(a,b),J(c,d))
    g = J(M(J(a,c),J(b,d)),M(J(a,d),J(b,c)))
    laws = [
      ("lattice-monotonic", M(a,b), J(a,c), True),
      ("modular", M(a,J(b,c)), J(b,M(J(a,b),c)), True),
      ("non-distributive", M(a,J(b,c)), J(M(a,b),M(a,c)), False),
      ("disjoint-label", a,b,False),
    ]
    for p in (2,3,5):
        yield ("fano-characteristic", p, f,g,p==2)
    for p in (2,3):
        for label,x,y,truth in laws:
            yield label,p,x,y,truth
        for _ in range(12):
            x,y = randterm(rng,rng.randrange(2,7)),randterm(rng,rng.randrange(2,7))
            yield "unselected-random",p,x,y,None
        for _ in range(4):
            t,u = randterm(rng,4),randterm(rng,3)
            yield "known-positive-absorption",p,M(t,J(t,u)),t,True
        for size in (3,4):
            pairs = [(V("s"+str(i)),V("t"+str(i))) for i in range(size)]
            x = fold(M,[J(l,r) for l,r in pairs])
            y = fold(J,[M(l,r) for l,r in pairs])
            yield "rectangle-growth",p,x,y,None


def checked_matrix(x,y,p,full=False):
    r = solve(x,y,p,full=full)
    ok = r["ok"]
    if ok:
        assert verify(x,y,r["matrix"],p,full=True)
    else:
        assert verify_witness(x,y,r["witness"],p,full=full)
    return r


def compose(left,right,width,p):
    return tuple(tuple(sum(z*v for z,v in zip(row,col)) % p
                       for row in zip(*left))
                 for col in right) if left else tuple((0,)*width for _ in right)


def pointed_pair(x,y,p,names):
    return from_term(y,p,names),from_term(x,p,names)


def direct_hom(x,y,p):
    source,target = pointed_pair(x,y,p,alphabet(x,y))
    f = hom(source,target)
    if f is not None:
        assert preserves(source,target,f)
    return f


def reduced_hom(x,y,p):
    source,target = pointed_pair(x,y,p,alphabet(x,y))
    s,t = reduce_core(source,BUDGET),reduce_core(target,BUDGET)
    f=hom(s["core"],t["core"])
    if f is not None:
        f=compose(t["embedding"],
                  compose(f,s["projection"],t["core"].n,p),target.n,p)
        assert preserves(source,target,f)
    return f,s,t


def form(r,names):
    c=r["core"]
    if not r["certified"] or c.n>3 or gl_size(c.p,c.n)>2000:
        return None
    return canonical_pointed(c.p,c.n,[c.labels[k] for k in names],c.v)


def canonical_map(a,b,ar,br):
    if a is None or b is None or a.key!=b.key:
        return None
    s,t=ar["core"],br["core"]
    iso=tuple(transfer(a,b,tuple(int(i==j) for i in range(s.n))) for j in range(s.n))
    assert preserves(s,t,iso)
    return compose(br["embedding"],
                   compose(iso,ar["projection"],t.n,s.p),
                   len(br["embedding"][0]) if br["embedding"] else 0,s.p)


def timed(fn,*args):
    t=time.perf_counter_ns()
    v=fn(*args)
    return v,(time.perf_counter_ns()-t)/1e6


def decision_rows():
    for fam,p,x,y,expected in cases():
        full,tf=timed(checked_matrix,x,y,p,True)
        small,ts=timed(checked_matrix,x,y,p,False)
        h,th=timed(direct_hom,x,y,p)
        core,tc=timed(lambda:solve_via_core(x,y,p,max_checks=BUDGET,verify_full=True))
        f=core["proof_map"]
        s,t=core["target_core"],core["source_core"]
        if core["ok"]:
            assert core["verified_compact"] and core["verified_full"]
        ok=small["ok"]
        assert full["ok"]==ok==(h is not None)==core["ok"]==(f is not None),(fam,p,x,y)
        assert expected is None or expected==ok,(fam,p)
        yield dict(family=fam,p=p,x=x,y=y,ok=ok,expected=expected,
                   full_ms=tf,compact_ms=ts,hom_ms=th,reduced_ms=tc,
                   full_equations=full["equations"],compact_equations=small["equations"],
                   variables=small["variables"],source_dims=s["dimension_history"],
                   target_dims=t["dimension_history"],core_certified=s["certified"] and t["certified"],
                   core_checks=s["checks"]+t["checks"],compact_certificate=small["matrix"],core_certificate=core["matrix"],inconsistency_witness=small["witness"])


def proof_transfer_cases():
    # Selected solely by fixed constructive laws, not by benchmark outputs.
    # Families are separate experiments. No learned ranking is trained.
    rng=random.Random(SEED+1)
    for p in (2,3):
        for i in range(8):
            x=randterm(rng,2+i%2,"abc")
            y=J(x,randterm(rng,2,"abc"))
            yield "dual-only",p,x,y,dual(y),dual(x)
            yield "redundant-absorption",p,x,y,M(x,J(x,z)),M(y,J(y,z))
            # The two contexts agree in modular lattices (not all lattices).
            left = lambda t:J(M(t,z),M(w,z))
            right = lambda t:M(J(M(t,z),w),z)
            yield "modular-representation",p,left(x),left(y),right(x),right(y)


def precompute(x,y,p,names):
    source,target=pointed_pair(x,y,p,names)
    f=hom(source,target)
    assert f is not None
    s,t=reduce_core(source,BUDGET),reduce_core(target,BUDGET)
    return source,target,f,s,t,form(s,names),form(t,names)


def coefficient_solution(columns, rhs, p):
    n=len(columns)
    a=[[col[i] % p for col in columns]+[rhs[i]%p] for i in range(len(rhs))]
    pivots=[]
    k=0
    for j in range(n):
        i=next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[k],a[i]=a[i],a[k]
        factor=pow(a[k][j],-1,p)
        a[k]=[u*factor%p for u in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:
                factor=a[i][j]
                a[i]=[(u-factor*v)%p for u,v in zip(a[i],a[k])]
        pivots.append(j)
        k+=1
    assert not any(row[-1] and not any(row[:-1]) for row in a)
    out=[0]*n
    for i,j in enumerate(pivots):
        out[j]=a[i][-1]
    return out


def map_to_matrix(x,y,p,f):
    rx,ry=compact_routes(x),compact_routes(y)
    lx,ly=labels(x),labels(y)
    xs=[tuple(int(i in r) for r in rx) for i in range(len(lx))]
    ys=[tuple(int(j in r) for r in ry) for j in range(len(ly))]
    matrix=[[0]*len(ly) for _ in lx]
    for j,name in enumerate(ly):
        indices=[i for i,a in enumerate(lx) if a==name]
        rhs=tuple(sum(row[k]*ys[j][k] for k in range(len(ry)))%p for row in zip(*f))
        coeff=coefficient_solution([xs[i] for i in indices],rhs,p)
        for i,c in zip(indices,coeff):
            matrix[i][j]=c
    assert verify(x,y,matrix,p,full=True)
    return matrix


def bridge_transfer(bank,x,y,p,names):
    bs,bt,f,_,_,_,_=bank
    s,t=pointed_pair(x,y,p,names)
    # This method searches both bridges anew; source proof is already known.
    left=hom(s,bs)
    right=hom(bt,t)
    if left is None or right is None:
        return False
    ans=compose(right,compose(f,left,bt.n,p),t.n,p)
    assert preserves(s,t,ans)
    return map_to_matrix(x,y,p,ans)


def key_transfer(bank,x,y,p,names):
    bs,bt,f,rs,rt,fs,ft=bank
    s,t=pointed_pair(x,y,p,names)
    qs,qt=reduce_core(s,BUDGET),reduce_core(t,BUDGET)
    gs,gt=form(qs,names),form(qt,names)
    # Both maps are determined by canonical coordinates, not searched as morphisms.
    left=canonical_map(gs,fs,qs,rs)
    right=canonical_map(ft,gt,rt,qt)
    if left is None or right is None:
        return False
    assert preserves(s,bs,left) and preserves(bt,t,right)
    ans=compose(right,compose(f,left,bt.n,p),t.n,p)
    assert preserves(s,t,ans)
    return map_to_matrix(x,y,p,ans)


def dual_transfer(x,y,tx,ty,p):
    r=checked_matrix(x,y,p,False)
    assert r["ok"]
    return verify(tx,ty,list(map(list,zip(*r["matrix"]))),p,full=True)


def transfer_rows():
    for family,p,x,y,tx,ty in proof_transfer_cases():
        direct,td=timed(checked_matrix,tx,ty,p,False)
        assert direct["ok"]
        if family=="dual-only":
            source,prep=timed(checked_matrix,x,y,p,False)
            matrix=list(map(list,zip(*source["matrix"])))
            ok,t=timed(lambda:verify(tx,ty,matrix,p,full=True))
            assert ok
            yield dict(family=family,p=p,x=x,y=y,tx=tx,ty=ty,direct_ms=td,
                       source_prep_ms=prep,dual_replay_ms=t,dual_hit=True,dual_certificate=matrix)
        else:
            names=alphabet(x,y,tx,ty)
            bank,prep=timed(precompute,x,y,p,names)
            br,tb=timed(bridge_transfer,bank,tx,ty,p,names)
            key,tk=timed(key_transfer,bank,tx,ty,p,names)
            assert br
            yield dict(family=family,p=p,x=x,y=y,tx=tx,ty=ty,direct_ms=td,
                       source_prep_ms=prep,bridge_ms=tb,bridge_hit=bool(br), bridge_certificate=br or None,
                       key_ms=tk,key_hit=bool(key), key_certificate=key or None,
                       source_core_dims=[bank[3]["core"].n,bank[4]["core"].n])


def negative_controls():
    f=M(J(a,b),J(c,d))
    g=J(M(J(a,c),J(b,d)),M(J(a,d),J(b,c)))
    cert=checked_matrix(f,g,2)
    assert cert["ok"]
    wrong=[p for p in (3,5) if not verify(f,g,cert["matrix"],p,full=True)]
    assert wrong==[3,5]
    names=alphabet(f,g)
    s2,t2=pointed_pair(f,g,2,names)
    s3,t3=pointed_pair(f,g,3,names)
    rejected=False
    try:
        hom(s2,t3)
    except ValueError:
        rejected=True
    assert rejected
    # Deliberately break a source implication without changing the paired label set.
    bank=precompute(a,J(a,b),2,["a","b"])
    assert not bridge_transfer(bank,a,b,2,["a","b"])
    assert not key_transfer(bank,a,b,2,["a","b"])
    return dict(fano_matrix_rejected_in=wrong,cross_field_hom_rejected=rejected,
                invalid_target_bridge_rejected=True,invalid_target_key_rejected=True)


def summary(rows,trows):
    out={}
    out["decisions"]={
        "n":len(rows),"valid":sum(r["ok"] for r in rows),
        "invalid":sum(not r["ok"] for r in rows),
        "expected_labels":sum(r["expected"] is not None for r in rows),
        "all_methods_agree":True,"core_certified_both":sum(r["core_certified"] for r in rows),
        "either_dim_reduced":sum(len(r["source_dims"])>1 or len(r["target_dims"])>1 for r in rows),
        "equations_full":sum(r["full_equations"] for r in rows),
        "equations_compact":sum(r["compact_equations"] for r in rows),
        "median_ms":{k:statistics.median(r[k] for r in rows) for k in ("full_ms","compact_ms","hom_ms","reduced_ms")},
        "total_ms":{k:sum(r[k] for r in rows) for k in ("full_ms","compact_ms","hom_ms","reduced_ms")}
    }
    out["transfer"]={}
    for fam in sorted({r["family"] for r in trows}):
        rr=[r for r in trows if r["family"]==fam]
        out["transfer"][fam]=dict(n=len(rr),
                                 hits={k:sum(r[k] for r in rr) for k in ("dual_hit","bridge_hit","key_hit") if k in rr[0]},
                                 median_ms={k:statistics.median(r[k] for r in rr) for k in rr[0] if k.endswith("_ms")})
    return out


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--out")
    args=parser.parse_args()
    rows=list(decision_rows())
    trows=list(transfer_rows())
    report=dict(summary=summary(rows,trows),decisions=rows,transfers=trows,negative_controls=negative_controls(),
                seed=SEED,core_budget=BUDGET,
                scope="Constructed finite-prime-field examples; all exact arithmetic, not Lean kernel timing. Timing is single paired pass; source preparation reported separately; GL cache may be warm in later cases. Transformed targets are unseen in source bank but deliberately same-fragment related terms, not independently discovered cross-theory morphisms.")
    print(json.dumps(report["summary"],indent=2))
    if args.out:
        with open(args.out,"w") as f: json.dump(report,f,separators=(",",":"))
