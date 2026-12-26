from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Signature:
    ops: tuple

    @property
    def width(self):
        return sum(1 << arity for _, arity in self.ops)

    def coordinates(self):
        offset = 0
        out = {}
        for op, arity in self.ops:
            out[op] = (arity, offset)
            offset += 1 << arity
        return out


@dataclass(frozen=True)
class Law:
    name: str
    variables: tuple
    lhs: object
    rhs: object


def monomials(values):
    return tuple(int(all(x for i, x in enumerate(values) if mask & (1 << i)))
                 for mask in range(1 << len(values)))


def affine(expr, env, coordinates):
    if isinstance(expr, int):
        return 0, expr
    if isinstance(expr, str):
        return 0, env[expr]
    op, *args = expr
    arity, offset = coordinates[op]
    if len(args) != arity:
        raise ValueError("arity mismatch")
    values = [affine(arg, env, coordinates) for arg in args]
    if any(mask for mask, _ in values):
        raise ValueError("nested unknown operation is not affine in coefficient slots")
    bits = monomials([v for _, v in values])
    return sum(bit << (offset + i) for i, bit in enumerate(bits)), 0


def constraints(signature, laws):
    coords = signature.coordinates()
    rows = []
    for law in laws:
        for inputs in product((0, 1), repeat=len(law.variables)):
            env = dict(zip(law.variables, inputs))
            a, x = affine(law.lhs, env, coords)
            b, y = affine(law.rhs, env, coords)
            rows.append((a ^ b, x ^ y))
    return rows


def solve(width, rows):
    pivots = {}
    cancellations = 0
    for coeff, rhs in rows:
        mask = coeff | (rhs << width)
        while mask & ((1 << width) - 1):
            pivot = (mask & ((1 << width) - 1)).bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = mask
                break
            mask ^= pivots[pivot]
            cancellations += 1
        else:
            if mask:
                return [], len(pivots), cancellations, False
    free = sorted(set(range(width)) - pivots.keys())
    answers = []
    for fbits in product((0, 1), repeat=len(free)):
        assignment = sum(bit << i for i, bit in zip(free, fbits))
        for pivot, mask in sorted(pivots.items()):
            val = (((mask & ((1 << width) - 1)) & assignment).bit_count() & 1) ^ (mask >> width)
            assignment |= val << pivot
        answers.append(assignment)
    assert all((mask & ans).bit_count() % 2 == rhs for ans in answers for mask, rhs in rows)
    return answers, len(pivots), cancellations, True


def unpack(signature, candidate):
    return {op: tuple((candidate >> (offset + i)) & 1 for i in range(1 << arity))
            for op, (arity, offset) in signature.coordinates().items()}


def synthesize(signature, laws):
    rows = constraints(signature, laws)
    candidates, rank, cancellations, consistent = solve(signature.width, rows)
    return candidates, {"coefficient_variables": signature.width,
                         "affine_rows": len(rows),
                         "rank": rank,
                         "row_xors": cancellations,
                         "consistent": consistent,
                         "complete_assignments": len(candidates)}

