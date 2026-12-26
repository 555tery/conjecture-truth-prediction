import argparse
import hashlib
import json
from pathlib import Path
import run

RULES = (
    ("left_identity", ("commutative", "right_identity"), "generic_left"),
    ("right_identity", ("commutative", "left_identity"), "generic_right"),
    ("left_inverse", ("commutative", "right_inverse"), "generic_left_inverse"),
    ("right_inverse", ("commutative", "left_inverse"), "generic_right_inverse"),
    ("zero_independent", ("recovery", "right_inverse"), "generic_zero"),
    ("neg_independent", ("recovery", "zero_independent", "left_identity"), "generic_neg"),
    ("add_independent", ("recovery", "neg_independent", "left_identity", "right_identity",
                         "left_inverse", "associative"), "generic_add"),
)

GENERIC_NAMES = {"generic_left", "generic_right", "generic_left_inverse", "generic_right_inverse",
                 "generic_zero", "generic_neg", "generic_double_neg", "generic_add"}
FIXED_ANCHOR = {"left_identity", "right_identity", "left_inverse", "right_inverse",
                "associative", "commutative", "recovery"}
ALL_LAWS = FIXED_ANCHOR | {"zero_independent", "neg_independent", "add_independent"}


def derive(index, c, field, deps, theorem):
    z = run.render(c["zero"], {"a": "a"})
    n = run.render(c["neg"], {"a": "a", "x": "x"})
    p = run.render(c["add"], {"a": "a", "x": "x", "y": "y"})
    add = f"(fun x y => {p})"
    neg = f"(fun x => {n})"
    zfam = f"(fun a => {z})"
    nfam = f"(fun a x => {n})"
    pfam = f"(fun a x y => {p})"
    name = f"candidate_{index}_{field}"
    if field in {"left_identity", "right_identity", "left_inverse", "right_inverse"}:
        terms = [add, z]
        if field.endswith("inverse"):
            terms.append(neg)
        terms.extend(f"(candidate_{index}_{d} op h a)" for d in deps)
        terms.append("x")
    else:
        terms = ["op", zfam, nfam, pfam]
        terms.extend(f"(candidate_{index}_{d} op h)" for d in deps)
        terms.extend({"zero_independent": ["a", "b"], "neg_independent": ["a", "b", "x"],
                      "add_independent": ["a", "b", "x", "y"]}[field])
    prop = dict((f, (args, g)) for f, args, g in run.goals(c))[field]
    return (f"theorem {name} {run.BIND} ({prop[0]} : A) :\n"
            f"    {prop[1]} :=\n  {theorem} {' '.join(terms)}\n#print axioms {name}\n")


def closure(candidates, baseline, source, generic, lean, timeout):
    required_raw = set(baseline["verified_declarations"])
    code, raw_log = run.lean_eval(lean, source, timeout * (baseline["proved_obligations"]+1))
    records = run.axiom_records(raw_log)
    if code != 0 or set(records) != required_raw or any(not set(x) <= run.ALLOWED for x in records.values()):
        raise RuntimeError(f"baseline certificate replay failed: {raw_log}")
    known = {i: set() for i in range(len(candidates))}
    for row in baseline["details"]:
        if row["status"] == "PROVED":
            known[row["index"]].add(row["obligation"])
    raw_counts = {i: set(x) for i, x in known.items()}
    text = source.rsplit("end Tarski543Baseline", 1)[0] + "\n" + generic + "\n"
    derived = []
    for i, c in enumerate(candidates):
        while True:
            changed = False
            for field, deps, lemma in RULES:
                if field in known[i] or not set(deps) <= known[i]:
                    continue
                text += derive(i, c, field, deps, lemma)
                known[i].add(field)
                derived.append({"index": i, "id": c.get("id", i), "obligation": field,
                                "from": list(deps), "generic_lemma": lemma})
                changed = True
            if not changed:
                break
    full = sorted(i for i, ls in known.items() if ALL_LAWS <= ls)
    new_models = sorted(set(full) - set(baseline["full_candidates"]))
    if new_models:
        if not baseline["full_candidates"]:
            text += run.STRUCTURE
        text += "\n".join(run.model(i, candidates[i]) for i in new_models)
    text += run.CLOSE
    expected = required_raw | {f"Tarski543Baseline.{n}" for n in GENERIC_NAMES}
    expected |= {f"Tarski543Baseline.candidate_{r['index']}_{r['obligation']}" for r in derived}
    expected |= {f"Tarski543Baseline.model_{i}" for i in new_models}
    code, log = run.lean_eval(lean, text, timeout * (len(expected)+1))
    found = run.axiom_records(log)
    if code != 0 or set(found) != expected or any(not set(x) <= run.ALLOWED for x in found.values()):
        raise RuntimeError(f"generic closure not certified: {log}")
    report = {
        "status": "PROVED" if full else ("PARTIAL" if derived else "UNKNOWN"),
        "target_complete": bool(full), "full_candidates": full, "new_models": new_models,
        "raw_proved_obligations": sum(len(x) for x in raw_counts.values()),
        "closure_proved_obligations": sum(len(x) for x in known.values()),
        "raw_fixed_anchor_complete": [i for i, ls in raw_counts.items() if FIXED_ANCHOR <= ls],
        "closure_fixed_anchor_complete": [i for i, ls in known.items() if FIXED_ANCHOR <= ls],
        "derived": derived, "verified_declarations": sorted(expected), "positive_axioms": found,
        "raw_laws_by_candidate": {i: sorted(ls) for i, ls in raw_counts.items()},
        "closed_laws_by_candidate": {i: sorted(ls) for i, ls in known.items()},
        "scope": "generic algebraic logic closure using only independently audited laws; separate from initial tactic search",
    }
    return report, text


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("candidates")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", default=".")
    parser.add_argument("--timeout", type=float, default=10)
    args = parser.parse_args()
    version = run.subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.37.0" not in version:
        raise ValueError(f"unsupported Lean version: {version}")
    out = Path(args.out)
    data = Path(args.candidates).read_bytes()
    baseline = json.loads((out/"baseline_report.json").read_text())
    if hashlib.sha256(data).hexdigest() != baseline["input_sha256"]:
        raise ValueError("frozen candidate hash mismatch")
    candidates = json.loads(data)
    if baseline.get("candidate_limit") is not None:
        candidates = candidates[:baseline["candidate_limit"]]
    report, source = closure(candidates, baseline, (out/"positive.lean").read_text(),
                             Path(__file__).with_name("generic.inc").read_text(), args.lean, args.timeout)
    report["input_sha256"] = baseline["input_sha256"]
    report["lean_version"] = version
    (out/"closure.lean").write_text(source)
    (out/"closure_report.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k != "positive_axioms"}, indent=2))


if __name__ == "__main__":
    main()
