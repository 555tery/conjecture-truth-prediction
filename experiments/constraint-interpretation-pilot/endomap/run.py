import argparse
import hashlib
import itertools
import json
from functools import lru_cache
from pathlib import Path
from dataclasses import dataclass

X = "X"
U = "Unit"


def arrow(a, b):
    return ("arrow", a, b)


@lru_cache(None)
def types(size):
    if size == 1:
        return (X, U)
    return tuple(arrow(a, b) for i in range(1, size-1)
                 for a in types(i) for b in types(size-1-i))


def splits(total, count):
    if count == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total-count+2):
        for rest in splits(total-first, count-1):
            yield (first,) + rest


@lru_cache(None)
def terms(ty, ctx, size):
    if size < 1:
        return ()
    if isinstance(ty, tuple):
        return tuple(("lam", b) for b in terms(ty[2], ctx + (ty[1],), size-1))
    out = []
    if ty == U and size == 1:
        out.append(("unit",))
    for head, domain in enumerate(ctx):
        args = []
        while isinstance(domain, tuple):
            args.append(domain[1])
            domain = domain[2]
        if domain != ty:
            continue
        for lens in splits(size-1-len(args), len(args)):
            pools = [terms(t, ctx, n) for t, n in zip(args, lens)]
            for actual in itertools.product(*pools):
                t = ("var", head)
                for a in actual:
                    t = ("app", t, a)
                out.append(t)
    return tuple(out)


def bounded_terms(ty, limit):
    return tuple(t for n in range(1, limit+1) for t in terms(ty, (), n))


@dataclass(frozen=True)
class Neutral:
    ty: object
    head: int
    args: tuple = ()


@dataclass(frozen=True)
class Closure:
    env: tuple
    body: tuple


def apply(f, x):
    if isinstance(f, Closure):
        return execute(f.body, f.env + (x,))
    if isinstance(f, Neutral) and isinstance(f.ty, tuple):
        return Neutral(f.ty[2], f.head, f.args + ((f.ty[1], x),))
    raise ValueError("ill-typed application")


def execute(t, env=()):
    if t[0] == "var":
        return env[t[1]]
    if t[0] == "unit":
        return ()
    if t[0] == "lam":
        return Closure(env, t[1])
    if t[0] == "app":
        return apply(execute(t[1], env), execute(t[2], env))
    raise ValueError(t)


def quote(ty, v, depth):
    if ty == U:
        return ("unit",)
    if isinstance(ty, tuple):
        return ("lam", quote(ty[2], apply(v, Neutral(ty[1], depth)), depth+1))
    if not isinstance(v, Neutral) or v.ty != ty:
        raise ValueError("bad normal form")
    out = ("var", v.head)
    for t, a in v.args:
        out = ("app", out, quote(t, a, depth))
    return out


def normalize(ty, term):
    return quote(ty, execute(term), 0)


def laws(ty, one, mul):
    z = execute(one)
    f = execute(mul)
    a, b, c = (Neutral(ty, i) for i in range(3))

    def m(x, y):
        return apply(apply(f, x), y)

    def eq(x, y):
        return quote(ty, x, 3) == quote(ty, y, 3)

    return (
        lambda: eq(m(z, a), a),
        lambda: eq(m(a, z), a),
        lambda: eq(m(m(a, b), c), m(a, m(b, c))),
    )


def fmt_type(t):
    if isinstance(t, tuple):
        return "(" + fmt_type(t[1]) + " → " + fmt_type(t[2]) + ")"
    return t


def fmt_term(t, depth=0):
    if t[0] == "var":
        return "x" + str(t[1])
    if t[0] == "unit":
        return "Unit.unit"
    if t[0] == "lam":
        return "(fun x" + str(depth) + " => " + fmt_term(t[1], depth+1) + ")"
    if t[0] == "app":
        return "(" + fmt_term(t[1], depth) + " " + fmt_term(t[2], depth) + ")"
    raise ValueError(t)


def synthesize(max_type=3, max_unit=4, max_binary=8):
    results = []
    frozen = []
    for size in range(1, max_type+1):
        for ty in types(size):
            mt = arrow(ty, arrow(ty, ty))
            ones = bounded_terms(ty, max_unit)
            muls = bounded_terms(mt, max_binary)
            pairs = len(ones)*len(muls)
            plain = []
            filtered = []
            checks = [0, 0, 0]
            for one, mul in itertools.product(ones, muls):
                probe = laws(ty, one, mul)
                verdict = tuple(check() for check in probe)
                if all(verdict):
                    plain.append((one, mul))
                for i, check in enumerate(probe):
                    checks[i] += 1
                    if not check():
                        break
                else:
                    filtered.append((one, mul))
            assert plain == filtered
            maps = sorted(set((normalize(ty, a), normalize(mt, b)) for a, b in plain), key=repr)
            for one, mul in maps:
                assert all(check() for check in laws(ty, one, mul))
                frozen.append({"id": len(frozen), "carrier": ty, "one": one, "mul": mul})
            results.append({
                "carrier": fmt_type(ty), "identity_terms": len(ones),
                "binary_terms": len(muls), "pairs": pairs, "plain_law_checks": pairs*3,
                "filtered_law_checks": sum(checks), "filtered_by_stage": checks,
                "normal_form_certifiable": len(plain), "deduplicated_models": len(maps),
            })
    return frozen, results


def frozen_bytes(maps):
    return (json.dumps(maps, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def emit_positive(maps):
    out = [
        "import Lean",
        "namespace ConstraintEndomap",
        "structure Presentation (A : Type) where",
        "  one : A",
        "  mul : A → A → A",
        "  left_id : ∀ a, mul one a = a",
        "  right_id : ∀ a, mul a one = a",
        "  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)",
        "",
    ]
    for row in maps:
        i = row["id"]
        out.extend([
            f"def model{i} (X : Type) : Presentation {fmt_type(row['carrier'])} where",
            f"  one := {fmt_term(row['one'])}",
            f"  mul := {fmt_term(row['mul'])}",
            "  left_id := by intro a; first | rfl | apply Subsingleton.elim",
            "  right_id := by intro a; first | rfl | apply Subsingleton.elim",
            "  assoc := by intro a b c; first | rfl | apply Subsingleton.elim",
            f"#print axioms model{i}",
            "",
        ])
    return "\n".join(out) + "\n"


def emit_corrupt():
    return """import Lean
namespace ConstraintCorrupt
structure Presentation (A : Type) where
  one : A
  mul : A → A → A
  left_id : ∀ a, mul one a = a
  right_id : ∀ a, mul a one = a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

def invalid (X : Type) : Presentation (X → X) where
  one := fun x => x
  mul := fun _ g => g
  left_id := by intro a; rfl
  right_id := by intro a; rfl
  assoc := by intro a b c; rfl
end ConstraintCorrupt
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=".")
    parser.add_argument("--stdout", action="store_true")
    args = parser.parse_args()
    maps, rows = synthesize()
    frozen = frozen_bytes(maps)
    digest = hashlib.sha256(frozen).hexdigest()
    if not args.stdout:
        path = Path(args.out)
        path.mkdir(parents=True, exist_ok=True)
        (path/"frozen_maps.json").write_bytes(frozen)
    from evaluate import evaluate
    transported, tail = evaluate(frozen)
    assert hashlib.sha256(frozen).hexdigest() == digest
    positive = emit_positive(maps) + tail + "\nend ConstraintEndomap\n"
    report = {
        "grammar": {"type_size": 3, "unit_term_size": 4, "binary_term_size": 8,
                    "constructors": ["X", "Unit", "arrow", "variable", "unit", "lambda", "application"]},
        "carriers": rows, "frozen_sha256": digest, "frozen_models": len(maps),
        "target_transport_candidates": transported,
        "certificate_status": "normal-form candidates; fresh Lean compile required",
        "scope": "bounded, eta-long beta-normal terms with Unit normalization; unmatched is not global impossibility",
    }
    for field in ("pairs", "plain_law_checks", "filtered_law_checks", "normal_form_certifiable"):
        report[field] = sum(row[field] for row in rows)
    if args.stdout:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        (path/"Positive.lean").write_text(positive)
        (path/"corrupt.lean").write_text(emit_corrupt())
        (path/"report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
        print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
