from pathlib import Path
from statistics import median
from time import perf_counter_ns
import json
from hashlib import sha256

from synthesis import Law, Signature, unpack, synthesize

ROOT = Path(__file__).resolve().parent
SIG = Signature((("o0", 2), ("o1", 2), ("o2", 1)))

ANCHORS = (
    Law("o0_neutral", ("x",), ("o0","x",0), "x"),
    Law("o0_bound", ("x",), ("o0","x",1), 1),
    Law("o0_left_neutral", ("x",), ("o0",0,"x"), "x"),
    Law("o0_idempotent", ("x",), ("o0","x","x"), "x"),
    Law("o1_neutral", ("x",), ("o1","x",1), "x"),
    Law("o1_bound", ("x",), ("o1","x",0), 0),
    Law("o1_left_neutral", ("x",), ("o1",1,"x"), "x"),
    Law("o1_idempotent", ("x",), ("o1","x","x"), "x"),
    Law("o2_bot", (), ("o2",0), 1),
    Law("o2_top", (), ("o2",1), 0),
)

HEADER = "namespace Calibration\n\nset_option linter.unusedSimpArgs false\n\nclass BooleanRingCore (R : Type) where\n  zero : R\n  one : R\n  add : R → R → R\n  mul : R → R → R\n  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)\n  add_comm : ∀ a b, add a b = add b a\n  add_zero : ∀ a, add a zero = a\n  add_self : ∀ a, add a a = zero\n  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)\n  mul_comm : ∀ a b, mul a b = mul b a\n  mul_one : ∀ a, mul a one = a\n  mul_zero : ∀ a, mul a zero = zero\n  mul_self : ∀ a, mul a a = a\n  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)\n\nvariable {R : Type} [BooleanRingCore R]\n\nlocal infixl:65 \" ⊞ \" => BooleanRingCore.add\nlocal infixl:70 \" ⊠ \" => BooleanRingCore.mul\nlocal notation \"𝟘\" => (BooleanRingCore.zero : R)\nlocal notation \"𝟙\" => (BooleanRingCore.one : R)\n\ntheorem left_add_zero (a : R) : 𝟘 ⊞ a = a :=\n  (BooleanRingCore.add_comm 𝟘 a).trans (BooleanRingCore.add_zero a)\ntheorem left_mul_zero (a : R) : 𝟘 ⊠ a = 𝟘 :=\n  (BooleanRingCore.mul_comm 𝟘 a).trans (BooleanRingCore.mul_zero a)\ntheorem left_mul_one (a : R) : 𝟙 ⊠ a = a :=\n  (BooleanRingCore.mul_comm 𝟙 a).trans (BooleanRingCore.mul_one a)\ntheorem add_mul (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by\n  rw [BooleanRingCore.mul_comm (a ⊞ b) c, BooleanRingCore.mul_add,\n    BooleanRingCore.mul_comm c a, BooleanRingCore.mul_comm c b]\ntheorem add_left_comm (a b c : R) : a ⊞ (b ⊞ c) = b ⊞ (a ⊞ c) := by\n  rw [← BooleanRingCore.add_assoc, BooleanRingCore.add_comm a b, BooleanRingCore.add_assoc]\ntheorem mul_left_comm (a b c : R) : a ⊠ (b ⊠ c) = b ⊠ (a ⊠ c) := by\n  rw [← BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm a b, BooleanRingCore.mul_assoc]\ntheorem add_cancel (a b : R) : a ⊞ (a ⊞ b) = b := by\n  rw [← BooleanRingCore.add_assoc, BooleanRingCore.add_self, left_add_zero]\ntheorem mul_repeat (a b : R) : a ⊠ (a ⊠ b) = a ⊠ b := by\n  rw [← BooleanRingCore.mul_assoc, BooleanRingCore.mul_self]\n\n"
REWRITES = """
  simp only [o0, o1, o2, add_mul, BooleanRingCore.mul_add,
    BooleanRingCore.add_assoc, BooleanRingCore.add_comm, add_left_comm,
    BooleanRingCore.mul_assoc, BooleanRingCore.mul_comm, mul_left_comm,
    BooleanRingCore.add_self, BooleanRingCore.mul_self, add_cancel, mul_repeat,
    BooleanRingCore.add_zero, left_add_zero, BooleanRingCore.mul_zero, left_mul_zero,
    BooleanRingCore.mul_one, left_mul_one]
"""


def expression(bits, args):
    terms = []
    for mask, bit in enumerate(bits):
        if bit:
            factors = [x for i, x in enumerate(args) if mask & (1 << i)]
            terms.append("(" + " ⊠ ".join(factors) + ")" if factors else "𝟙")
    return " ⊞ ".join(terms) or "𝟘"


def statement(law):
    return f"{emit_term(law.lhs)} = {emit_term(law.rhs)}"


def emit_lean(coeff):
    out = [HEADER]
    for op, arity in SIG.ops:
        args = tuple("xy"[:arity])
        out.append(f"def {op} ({' '.join(args)} : R) : R := {expression(coeff[op], args)}\n")
    for law in AXIOMS + HELD_OUT:
        bind = f" ({' '.join(law.variables)} : R)" if law.variables else ""
        out.append(f"theorem {law.name}{bind} : {statement(law)} := by{REWRITES}\n")
    out.append("structure AlgebraCore (R : Type) where\n"
               "  zero : R\n  one : R\n  o0 : R → R → R\n"
               "  o1 : R → R → R\n  o2 : R → R\n")
    for law in AXIOMS:
        prefix = f"∀ {' '.join(law.variables)} : R, " if law.variables else ""
        t = statement(law).replace("𝟘", "zero").replace("𝟙", "one")
        out.append(f"  {law.name} : {prefix}{t}\n")
    out.append("\ndef model : AlgebraCore R where\n  zero := 𝟘\n  one := 𝟙\n"
               "  o0 := o0\n  o1 := o1\n  o2 := o2\n")
    for law in AXIOMS:
        out.append(f"  {law.name} := {law.name}\n")
    out.append("\ntheorem nontrivial_preserved (h : 𝟘 ≠ 𝟙) : "
               "(model : AlgebraCore R).zero ≠ (model : AlgebraCore R).one := h\n")
    out.append("\ninstance boolRing : BooleanRingCore Bool where\n"
               "  zero := false\n  one := true\n  add := Bool.xor\n  mul := Bool.and\n")
    for name, args in (
        ("add_assoc","a b c"),("add_comm","a b"),("add_zero","a"),
        ("add_self","a"),("mul_assoc","a b c"),("mul_comm","a b"),
        ("mul_one","a"),("mul_zero","a"),("mul_self","a"),("mul_add","a b c")
    ):
        out.append(f"  {name} := by intro {args}; " + " <;> ".join("cases "+x for x in args.split()) + " <;> decide\n")
    out.append("theorem bool_model_nontrivial : (model : AlgebraCore Bool).zero ≠ "
               "(model : AlgebraCore Bool).one := nontrivial_preserved (by decide)\n")
    out.append("\n#print axioms model\n#print axioms bool_model_nontrivial\n")
    for law in HELD_OUT:
        out.append(f"#print axioms {law.name}\n")
    out.append("\nend Calibration\n")
    return "".join(out)


def emit_corrupt(coeff):
    bits = list(coeff["o0"])
    bits[0] ^= 1
    args = ("x", "y")
    terms = []
    for mask, bit in enumerate(bits):
        if bit:
            factors = [a for i, a in enumerate(args) if mask & (1 << i)]
            t = "true"
            for factor in factors:
                t = "(Bool.and " + t + " " + factor + ")"
            terms.append(t)
    expr = "false"
    for t in terms:
        expr = "(Bool.xor " + expr + " " + t + ")"
    return ("def corrupted (x y : Bool) : Bool := " + expr + "\n"
            "example : corrupted false false = true := by decide\n"
            "example : corrupted false false = false := by decide\n")


def rename_laws(laws, aliases):
    def rec(e):
        if isinstance(e, tuple):
            return (aliases[e[0]], *(rec(x) for x in e[1:]))
        return e
    return tuple(Law(law.name, law.variables, rec(law.lhs), rec(law.rhs)) for law in laws)


def constrained():
    candidates, stats = synthesize(SIG, ANCHORS)
    accepted, checks = [], 0
    for candidate in candidates:
        ok, count, _ = validate(SIG, candidate, AXIOMS)
        checks += count
        if ok:
            accepted.append(candidate)
    return accepted, {**stats, "law_evaluations": checks}


def timed(fn, repeats=7):
    results, times = [], []
    for _ in range(repeats):
        start = perf_counter_ns()
        results.append(fn())
        times.append(perf_counter_ns() - start)
    assert all(r == results[0] for r in results)
    return results[0], median(times) / 1e6


def main():
    synthesized, _ = synthesize(SIG, ANCHORS)
    manifest = json.dumps({"signature": SIG.ops, "candidates": synthesized}, sort_keys=True, indent=2) + "\n"
    (ROOT/"frozen_candidates.json").write_text(manifest)
    digest = sha256(manifest.encode()).hexdigest()
    global AXIOMS, HELD_OUT, exhaustive, validate, gf4_mul, emit_term
    from evaluate import AXIOMS, HELD_OUT, exhaustive, validate, gf4_mul, emit_term
    (found, constraint_stats), t_constraint = timed(constrained)
    (baseline, baseline_stats), t_baseline = timed(lambda: exhaustive(SIG, AXIOMS))
    assert found == baseline == synthesized and len(found) == 1
    assert sha256((ROOT/"frozen_candidates.json").read_bytes()).hexdigest() == digest
    coeff = unpack(SIG, found[0])
    success, held_checks, _ = validate(SIG, found[0], HELD_OUT)
    assert success
    impossible, contradiction_stats = synthesize(SIG, ANCHORS + (Law("contradiction", (), ("o2",0), 0),))
    assert impossible == [] and not contradiction_stats["consistent"]
    renamed = {"o0":"mysterious_b", "o1":"mysterious_a", "o2":"unary_unknown"}
    rsig = Signature(tuple((renamed[n], a) for n,a in reversed(SIG.ops)))
    rsol, _ = synthesize(rsig, rename_laws(tuple(reversed(ANCHORS)), renamed))
    assert len(rsol) == 1
    rcoeff = unpack(rsig, rsol[0])
    assert all(rcoeff[renamed[n]] == coeff[n] for n,a in SIG.ops)
    bad, _, failure = validate(SIG, found[0], AXIOMS, (0,1,2,3), gf4_mul)
    assert not bad
    corrupt = found[0] ^ 1
    bad, _, corruption = validate(SIG, corrupt, AXIOMS)
    assert not bad
    report = {
        "scope": "known-map calibration, full finite ANF grammar on fixed Boolean-ring carrier; no theorem discovery claim",
        "coefficient_order": "monomial bit masks, bit i means variable i present (0=constant)",
        "coefficient_bit_vectors": coeff,
        "frozen_candidates_sha256": digest,
        "constraints": constraint_stats,
        "exhaustive": baseline_stats,
        "accepted_assignments_each": len(found),
        "held_out_law_evaluations": held_checks,
        "held_out_verified": success,
        "nontrivial_finite_model": 0 != 1,
        "contradictory_constraints": contradiction_stats,
        "renamed_and_reordered_synthesis": True,
        "gf4_control_rejected": {"law": failure[0], "inputs": failure[1], "lhs": failure[2], "rhs": failure[3]},
        "corrupted_coefficients_rejected": {"law": corruption[0], "inputs": corruption[1], "lhs": corruption[2], "rhs": corruption[3]},
    }
    (ROOT/"report.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    (ROOT/"Generated.lean").write_text(emit_lean(coeff))
    (ROOT/"Generated_corrupt.lean").write_text(emit_corrupt(coeff))
    print(json.dumps(report,indent=2,sort_keys=True))
    print(json.dumps({"timing_median_ms": {"constraints_and_validation": t_constraint,
                                          "exhaustive_and_validation": t_baseline},
                      "repetitions": 7},indent=2))


if __name__ == "__main__":
    main()

