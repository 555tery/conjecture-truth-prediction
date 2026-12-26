from itertools import product
from synthesis import Law, unpack

J = lambda x, y: ("o0", x, y)
M = lambda x, y: ("o1", x, y)
C = lambda x: ("o2", x)

x, y, z = "x", "y", "z"

AXIOMS = (
    Law("join_comm", (x,y), J(x,y), J(y,x)),
    Law("join_assoc", (x,y,z), J(J(x,y),z), J(x,J(y,z))),
    Law("join_idem", (x,), J(x,x), x),
    Law("meet_comm", (x,y), M(x,y), M(y,x)),
    Law("meet_assoc", (x,y,z), M(M(x,y),z), M(x,M(y,z))),
    Law("meet_idem", (x,), M(x,x), x),
    Law("join_absorb", (x,y), J(x,M(x,y)), x),
    Law("meet_absorb", (x,y), M(x,J(x,y)), x),
    Law("join_distrib", (x,y,z), J(x,M(y,z)), M(J(x,y),J(x,z))),
    Law("meet_distrib", (x,y,z), M(x,J(y,z)), J(M(x,y),M(x,z))),
    Law("join_zero", (x,), J(x,0), x),
    Law("join_one", (x,), J(x,1), 1),
    Law("meet_zero", (x,), M(x,0), 0),
    Law("meet_one", (x,), M(x,1), x),
    Law("join_compl", (x,), J(x,C(x)), 1),
    Law("meet_compl", (x,), M(x,C(x)), 0),
)

HELD_OUT = (
    Law("held_compl_involutive", (x,), C(C(x)), x),
    Law("held_de_morgan_join", (x,y), C(J(x,y)), M(C(x),C(y))),
    Law("held_de_morgan_meet", (x,y), C(M(x,y)), J(C(x),C(y))),
)


def value(expr, env, coeff, plus, times):
    if isinstance(expr, int):
        return expr
    if isinstance(expr, str):
        return env[expr]
    op, *args = expr
    args = [value(a, env, coeff, plus, times) for a in args]
    out = 0
    for mask, bit in enumerate(coeff[op]):
        if bit:
            t = 1
            for i, a in enumerate(args):
                if mask & (1 << i):
                    t = times(t, a)
            out = plus(out, t)
    return out


def gf2_mul(a, b):
    return a & b


def gf4_mul(a, b):
    c = 0
    for i in range(2):
        if b & (1 << i):
            c ^= a << i
    if c & 4:
        c ^= 7
    return c


def validate(signature, candidate, laws, domain=(0, 1), times=gf2_mul):
    coeff = unpack(signature, candidate)
    checked = 0
    for law in laws:
        for inputs in product(domain, repeat=len(law.variables)):
            env = dict(zip(law.variables, inputs))
            a = value(law.lhs, env, coeff, int.__xor__, times)
            b = value(law.rhs, env, coeff, int.__xor__, times)
            checked += 1
            if a != b:
                return False, checked, (law.name, inputs, a, b)
    return True, checked, None


def exhaustive(signature, laws):
    accepted, checks = [], 0
    for candidate in range(1 << signature.width):
        valid, count, _ = validate(signature, candidate, laws)
        checks += count
        if valid:
            accepted.append(candidate)
    return accepted, {"complete_assignments": 1 << signature.width,
                      "law_evaluations": checks}


def emit_term(expr):
    if isinstance(expr, int):
        return "𝟙" if expr else "𝟘"
    if isinstance(expr, str):
        return expr
    op, *args = expr
    return "(" + op + " " + " ".join(emit_term(a) for a in args) + ")"

