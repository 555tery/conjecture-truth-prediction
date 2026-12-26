from dataclasses import dataclass, field
from hashlib import sha256
from itertools import product
from pathlib import Path
from time import perf_counter
import json

ROOT = Path(__file__).resolve().parent
LIMIT = 3
TOP = 20


def axiom543(n, table):
    for x, y, z in product(range(n), repeat=3):
        if table[y*n + table[z*n + table[x*n + table[y*n+z]]]] != x:
            return False
    return True


def latin_models(n):
    table = [0] * (n*n)
    rows, cols = [0]*n, [0]*n
    total, models = 0, []
    full = (1 << n) - 1

    def visit(i):
        nonlocal total
        if i == n*n:
            total += 1
            if axiom543(n, table):
                models.append(tuple(table))
            return
        r, c = divmod(i, n)
        free = full & ~(rows[r] | cols[c])
        while free:
            bit = free & -free
            free ^= bit
            table[i] = bit.bit_length() - 1
            rows[r] ^= bit
            cols[c] ^= bit
            visit(i+1)
            rows[r] ^= bit
            cols[c] ^= bit

    visit(0)
    return total, models


def brute_models(n):
    return [t for t in product(range(n), repeat=n*n) if axiom543(n, t)]


@dataclass
class SignatureClass:
    index: int
    signature: bytes
    terms: list = field(default_factory=list)


@dataclass
class Term:
    ast: object
    size: int
    cls: SignatureClass


def serial(value):
    return json.dumps(value, separators=(",", ":"), ensure_ascii=True)


def independent(sig, vars, models):
    offset = 0
    for n, _ in models:
        block = n ** (len(vars)-1)
        reference = sig[offset:offset+block]
        for a in range(1, n):
            if sig[offset+a*block:offset+(a+1)*block] != reference:
                return False
        offset += n*block
    return True


def term_classes(vars, models):
    assert vars[0] == "a"
    env = [(n, table, a) for n, table in models
           for a in product(range(n), repeat=len(vars))]
    classes, levels, cache = {}, [], {}

    def add(ast, size, sig, level):
        c = classes.get(sig)
        if c is None:
            c = SignatureClass(len(classes), sig)
            classes[sig] = c
        t = Term(ast, size, c)
        c.terms.append(t)
        level.append(t)

    level = []
    for i, v in enumerate(vars):
        add(v, 0, bytes(a[i] for _, _, a in env), level)
    levels.append(level)
    for k in range(1, LIMIT+1):
        level = []
        for i in range(k):
            for l in levels[i]:
                for r in levels[k-i-1]:
                    key = (l.cls.index, r.cls.index)
                    sig = cache.get(key)
                    if sig is None:
                        a, b = l.cls.signature, r.cls.signature
                        sig = bytes(t[n*x+y] for (n,t,_), x,y in zip(env,a,b))
                        cache[key] = sig
                    add(["op", l.ast, r.ast], k, sig, level)
        levels.append(level)

    passing = [c for c in classes.values() if independent(c.signature, vars, models)]
    for c in passing:
        c.terms.sort(key=lambda t: (t.size, serial(t.ast)))
    passing.sort(key=lambda c:(c.terms[0].size, serial(c.terms[0].ast)))
    terms = [t for c in passing for t in c.terms]
    count = sum(map(len, levels))
    return passing, terms, {
        "syntax_terms": count,
        "syntax_terms_by_size": list(map(len, levels)),
        "distinct_finite_signatures": len(classes),
        "independent_signatures": len(passing),
        "independent_syntax_terms": len(terms),
        "distinct_signature_pairs_evaluated": len(cache),
    }


def group_laws(z, ng, ad, models):
    zo = no = ao = 0
    checks = 0
    for n, _ in models:
        Z = z[zo]
        for x in range(n):
            nx = ng[no+x]
            checks += 1
            if ad[ao+x*n+Z] != x:
                return False, checks
            checks += 1
            if ad[ao+Z*n+x] != x:
                return False, checks
            checks += 1
            if ad[ao+x*n+nx] != Z:
                return False, checks
            checks += 1
            if ad[ao+nx*n+x] != Z:
                return False, checks
            for y in range(n):
                xy = ad[ao+x*n+y]
                checks += 1
                if xy != ad[ao+y*n+x]:
                    return False, checks
                for w in range(n):
                    checks += 1
                    if ad[ao+xy*n+w] != ad[ao+x*n+ad[ao+y*n+w]]:
                        return False, checks
        zo += n
        no += n*n
        ao += n*n*n
    return True, checks


def recovery(ng, ad, models):
    no = ao = checks = 0
    for n, t in models:
        for x, y in product(range(n), repeat=2):
            checks += 1
            if t[x*n+y] != ad[ao+x*n+ng[no+y]]:
                return False, checks
        no += n*n
        ao += n*n*n
    return True, checks


def record(z, n, a, recovers):
    return {"zero":z.ast,"neg":n.ast,"add":a.ast,
            "size":z.size+n.size+a.size,"zero_size":z.size,
            "neg_size":n.size,"add_size":a.size,"recovers":recovers}


def ordered(records):
    records.sort(key=lambda r:(r["size"], serial([r["zero"],r["neg"],r["add"]])))
    for i,r in enumerate(records,1):
        r["id"] = f"candidate{i:03d}"
    return records


def class_search(zc,nc,ac,models):
    records, checks, rc, accepted, count = [], 0, 0, 0, 0
    for z,n,a in product(zc,nc,ac):
        count += 1
        good, c = group_laws(z.signature,n.signature,a.signature,models)
        checks += c
        if good:
            accepted += 1
            recover, c = recovery(n.signature,a.signature,models)
            rc += c
            records.extend(record(zz,nn,aa,recover) for zz,nn,aa in product(z.terms,n.terms,a.terms))
    return ordered(records), {"group_candidate_checks":count,"group_equations_checked":checks,
                              "recovery_equations_checked":rc,"group_classes_accept":accepted}


def syntactic_search(zt,nt,at,models):
    records, checks, rc, count = [], 0, 0, 0
    for z,n,a in product(zt,nt,at):
        count += 1
        good, c = group_laws(z.cls.signature,n.cls.signature,a.cls.signature,models)
        checks += c
        if good:
            recover, c = recovery(n.cls.signature,a.cls.signature,models)
            rc += c
            records.append(record(z,n,a,recover))
    return ordered(records), {"group_candidate_checks":count,"group_equations_checked":checks,
                              "recovery_equations_checked":rc}


def write(name,obj):
    data = json.dumps(obj,indent=2,ensure_ascii=True)+"\n"
    (ROOT/name).write_text(data)
    return sha256(data.encode()).hexdigest()


def obligations():
    Z=lambda a:["zero",a]
    N=lambda a,x:["neg",a,x]
    A=lambda a,x,y:["add",a,x,y]
    a,b,x,y,z="a","b","x","y","z"
    eqs=[
        ("zero_independence", [a,b], Z(a),Z(b)),
        ("neg_independence", [a,b,x], N(a,x),N(b,x)),
        ("add_independence", [a,b,x,y], A(a,x,y),A(b,x,y)),
        ("left_identity", [a,x], A(a,Z(a),x),x),
        ("right_identity", [a,x], A(a,x,Z(a)),x),
        ("left_inverse", [a,x], A(a,N(a,x),x),Z(a)),
        ("right_inverse", [a,x], A(a,x,N(a,x)),Z(a)),
        ("comm", [a,x,y], A(a,x,y),A(a,y,x)),
        ("assoc", [a,x,y,z], A(a,A(a,x,y),z),A(a,x,A(a,y,z))),
        ("recovery_extra", [a,x,y], ["op",x,y], A(a,x,N(a,y))),
    ]
    return {"source_axiom":{"vars":[x,y,z],"lhs":x,
                             "rhs":["op",y,["op",z,["op",x,["op",y,z]]]]},
            "parameter":"a is an arbitrary element of a nonempty carrier; independence quantified explicitly",
            "candidate_call_convention":{"zero":["a"],"neg":["a","x"],"add":["a","x","y"]},
            "universal_equations":[{"name":k,"vars":v,"lhs":l,"rhs":r} for k,v,l,r in eqs],
            "scope":"Equations are obligations only, never assumed universal by the finite-model generator."}


def main():
    timings={}
    start=perf_counter()
    models=[]
    modelstats={}
    for n in range(2,6):
        total, accepted=latin_models(n)
        row={"latin_squares":total,"axiom_satisfying_tables":len(accepted)}
        if n<=3:
            brute=brute_models(n)
            assert set(brute)==set(accepted)
            row["all_binary_tables_brute_checked"]=n**(n*n)
        models.extend((n,t) for t in accepted)
        modelstats[str(n)]=row
    timings["all_model_generation_seconds"]=perf_counter()-start
    assert [r["latin_squares"] for r in modelstats.values()]==[2,12,576,161280]
    assert [r["axiom_satisfying_tables"] for r in modelstats.values()]==[2,3,16,30]

    start=perf_counter()
    zc,zt,zr=term_classes(("a",),models)
    nc,nt,nr=term_classes(("a","x"),models)
    ac,at,ar=term_classes(("a","x","y"),models)
    timings["shared_term_signature_generation_seconds"]=perf_counter()-start
    start=perf_counter()
    survivors,optimized=class_search(zc,nc,ac,models)
    timings["class_search_seconds"]=perf_counter()-start
    start=perf_counter()
    baseline,plain=syntactic_search(zt,nt,at,models)
    timings["syntactic_baseline_seconds"]=perf_counter()-start
    assert baseline==survivors and len(survivors)==144
    assert survivors and survivors[0]["size"]==6
    projection = next(t for t in at if t.ast == "x")
    degenerate_ok, _ = group_laws(zc[0].signature,nc[0].signature,projection.cls.signature,models)
    assert not degenerate_ok
    top=survivors[:TOP]
    report={"grammar":{"max_op_nodes_per_term":LIMIT,"zero_vars":["a"],
                       "neg_vars":["a","x"],"add_vars":["a","x","y"],
                       "candidate_order":"total op nodes then lexicographic minified AST JSON array [zero,neg,add]"},
            "model_generation":modelstats,"total_labeled_models":len(models),
            "term_generation":{"zero":zr,"neg":nr,"add":ar},
            "raw_syntax_cartesian_triples":zr["syntax_terms"]*nr["syntax_terms"]*ar["syntax_terms"],
            "parameter_independent_syntax_triples":len(zt)*len(nt)*len(at),
            "parameter_independent_class_triples":len(zc)*len(nc)*len(ac),
            "class_search":optimized,"syntactic_baseline_after_same_independence_filter":plain,
            "finite_group_survivor_syntax_count":len(survivors),
            "finite_recovery_survivor_syntax_count":sum(r["recovers"] for r in survivors),
            "top_candidates":len(top),"minimal_total_ops":survivors[0]["size"],
            "degenerate_add_projection_rejected": not degenerate_ok,
            "scope":"bounded finite-model candidate generation only; no universal group law or recovery is established here"}
    report["model_tables_sha256"]=write("models.json",[{"n":n,"table":t} for n,t in models])
    report["survivors_sha256"]=write("survivors.json",survivors)
    report["top_sha256"]=write("top_candidates.json",top)
    report["obligations_sha256"]=write("obligations.json",obligations())
    write("report.json",report)
    print(json.dumps(report,indent=2))
    print(json.dumps({"observed_wall_clock":timings},indent=2))


if __name__=="__main__":
    main()

