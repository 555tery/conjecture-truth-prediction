import argparse
import concurrent.futures
import hashlib
import json
import re
import subprocess
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HEADER = """import Lean
universe u
namespace Tarski543Baseline
"""
HYP = "(h : ∀ x y z : A, x = op y (op z (op x (op y z))))"
BIND = "{A : Type u} (op : A → A → A) " + HYP
CLOSE = "\nend Tarski543Baseline\n"
SOURCE_CONTROL = f"""theorem source_sanity {BIND} (x y z : A) :
    x = op y (op z (op x (op y z))) := h x y z
#print axioms source_sanity
"""
CORRUPT = """import Lean
namespace Tarski543Corrupt
def badAdd (_ _ : Bool) : Bool := false
theorem corruptRightIdentity : badAdd true false = true := by decide
end Tarski543Corrupt
"""


def render(term, env):
    if isinstance(term, str) and term in env:
        return env[term]
    if isinstance(term, list) and len(term) == 3 and term[0] == "op":
        return f"(op {render(term[1], env)} {render(term[2], env)})"
    raise ValueError(f"invalid candidate term: {term!r}")


def goals(c):
    def w(a):
        return render(c["zero"], {"a": a})

    def n(a, x):
        return render(c["neg"], {"a": a, "x": x})

    def p(a, x, y):
        return render(c["add"], {"a": a, "x": x, "y": y})

    a, b, x, y, z = "a", "b", "x", "y", "z"
    return [
        ("zero_independent", "a b", f"{w(a)} = {w(b)}"),
        ("neg_independent", "a b x", f"{n(a,x)} = {n(b,x)}"),
        ("add_independent", "a b x y", f"{p(a,x,y)} = {p(b,x,y)}"),
        ("left_identity", "a x", f"{p(a,w(a),x)} = x"),
        ("right_identity", "a x", f"{p(a,x,w(a))} = x"),
        ("left_inverse", "a x", f"{p(a,n(a,x),x)} = {w(a)}"),
        ("right_inverse", "a x", f"{p(a,x,n(a,x))} = {w(a)}"),
        ("associative", "a x y z", f"{p(a,p(a,x,y),z)} = {p(a,x,p(a,y,z))}"),
        ("commutative", "a x y", f"{p(a,x,y)} = {p(a,y,x)}"),
        ("recovery", "a x y", f"op x y = {p(a,x,n(a,y))}"),
    ]


def declaration(index, goal, heartbeats):
    field, args, prop = goal
    name = f"candidate_{index}_{field}"
    decl = f"""set_option maxHeartbeats {heartbeats} in
theorem {name} {BIND} ({args} : A) :
    {prop} := by
  first
  | rfl
  | (simp only [h]; done)
  | grind
#print axioms {name}
"""
    return name, decl


def axiom_records(log):
    out = {}
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    for m in re.finditer(pattern, log):
        out[m.group(1)] = sorted(x.strip() for x in (m.group(2) or "").split(",") if x.strip())
    return out


def lean_eval(lean, source, timeout):
    try:
        p = subprocess.run([lean, "--stdin"], input=source, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=timeout, check=False)
        return p.returncode, p.stdout
    except subprocess.TimeoutExpired as e:
        msg = e.stdout or ""
        if isinstance(msg, bytes):
            msg = msg.decode(errors="replace")
        return None, msg


def consume(lean, timeout, case):
    i, ident, field, name, section = case
    code, log = lean_eval(lean, HEADER + section + CLOSE, timeout)
    fq = "Tarski543Baseline." + name
    axes = axiom_records(log).get(fq)
    verified = code == 0 and axes is not None and set(axes) <= ALLOWED
    if verified:
        status = "PROVED"
    elif code is None:
        status = "UNKNOWN_WALL_TIMEOUT"
    elif "maxHeartbeats" in log or "heartbeat" in log.lower():
        status = "UNKNOWN_HEARTBEAT_LIMIT"
    elif axes is not None and not set(axes) <= ALLOWED and "sorryAx" not in axes:
        status = "UNKNOWN_AXIOM_AUDIT"
    elif code == 0:
        status = "UNKNOWN_AUDIT_FAILURE"
    else:
        status = "UNKNOWN_UNCLOSED"
    result = {"index": i, "id": ident, "obligation": field, "status": status,
              "returncode": code, "declaration": fq if verified else None,
              "axioms": axes if verified else None}
    if not verified:
        result["diagnostic"] = log[:1600]
    return result, section if verified else None


STRUCTURE = """structure AbelianGroupPresentation (A : Type u) where
  zero : A
  neg : A → A
  add : A → A → A
  left_identity : ∀ x, add zero x = x
  right_identity : ∀ x, add x zero = x
  left_inverse : ∀ x, add (neg x) x = zero
  right_inverse : ∀ x, add x (neg x) = zero
  associative : ∀ x y z, add (add x y) z = add x (add y z)
  commutative : ∀ x y, add x y = add y x
"""


def model(index, c):
    z = render(c["zero"], {"a": "a"})
    n = render(c["neg"], {"a": "a", "x": "x"})
    p = render(c["add"], {"a": "a", "x": "x", "y": "y"})
    fields = ("left_identity", "right_identity", "left_inverse", "right_inverse",
              "associative", "commutative")
    out = [f"def model_{index} {BIND} (a : A) : AbelianGroupPresentation A where",
           f"  zero := {z}", f"  neg := fun x => {n}", f"  add := fun x y => {p}"]
    out.extend(f"  {field} := candidate_{index}_{field} op h a" for field in fields)
    out.append(f"#print axioms model_{index}")
    return "\n".join(out) + "\n"


def evaluate(data, lean, heartbeats, timeout, jobs, candidate_limit=None):
    if not isinstance(data, list) or not data:
        raise ValueError("expected nonempty frozen candidate list")
    if candidate_limit is not None:
        data = data[:candidate_limit]
    cases = []
    for i, c in enumerate(data):
        for goal in goals(c):
            name, section = declaration(i, goal, heartbeats)
            cases.append((i, c.get("id", i), goal[0], name, section))
    sanity_code, sanity_log = lean_eval(lean, HEADER + SOURCE_CONTROL + CLOSE, timeout)
    assert sanity_code == 0 and "Tarski543Baseline.source_sanity" in axiom_records(sanity_log), sanity_log
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(lambda c: consume(lean, timeout, c), cases))
    details = [x[0] for x in results]
    found = {i: [] for i in range(len(data))}
    for x in details:
        if x["status"] == "PROVED":
            found[x["index"]].append(x["obligation"])
    full = [i for i in found if len(found[i]) == 10]
    sections = [HEADER, SOURCE_CONTROL, *(x[1] for x in results if x[1] is not None)]
    if full:
        sections.append(STRUCTURE)
        sections.extend(model(i, data[i]) for i in full)
    sections.append(CLOSE)
    positive = "\n".join(sections)
    code, log = lean_eval(lean, positive, max(timeout, timeout * (1 + sum(len(x) for x in found.values()))))
    actual = axiom_records(log)
    expected = {"Tarski543Baseline.source_sanity"}
    expected.update(x["declaration"] for x in details if x["declaration"])
    expected.update(f"Tarski543Baseline.model_{i}" for i in full)
    if code != 0 or set(actual) != expected or any(not set(x) <= ALLOWED for x in actual.values()):
        raise RuntimeError(f"positive replay failed; no certificate published: {log}")
    bad_code, bad_log = lean_eval(lean, CORRUPT, timeout)
    if bad_code is None or bad_code == 0 or "is false" not in bad_log:
        raise RuntimeError(f"corrupt control did not fail as expected: {bad_log}")
    verified = sum(len(x) for x in found.values())
    counts = {}
    for row in details:
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    summary = {
        "status": "PROVED" if full else ("PARTIAL" if verified else "UNKNOWN"),
        "target_complete": bool(full), "full_candidates": full,
        "candidate_count": len(data), "obligation_count": len(details), "proved_obligations": verified,
        "status_counts": counts, "verified_declarations": sorted(expected),
        "discovery_declarations": sorted(expected - {"Tarski543Baseline.source_sanity"}),
        "positive_axioms": actual, "input_only_control": "Tarski543Baseline.source_sanity",
        "corrupt_control": {"returncode": bad_code, "diagnostic": bad_log},
        "max_heartbeats_per_obligation": heartbeats, "wall_timeout_seconds_per_obligation": timeout,
        "tactics": ["rfl", "simp only [h]", "grind"],
        "anchor_parameter": "arbitrary a : A, no chosen global inhabitant",
        "proof_scope": "independent obligations, no previously discovered lemmas; failure is unknown",
        "details": details,
    }
    return summary, positive


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("candidates")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", default=".")
    parser.add_argument("--heartbeats", type=int, default=50000)
    parser.add_argument("--timeout", type=float, default=10)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--candidate-limit", type=int)
    args = parser.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.37.0" not in version:
        raise ValueError(f"unsupported Lean version: {version}")
    content = Path(args.candidates).read_bytes()
    data = json.loads(content)
    summary, positive = evaluate(data, args.lean, args.heartbeats, args.timeout, args.jobs, args.candidate_limit)
    summary["lean_version"] = version
    summary["input_sha256"] = hashlib.sha256(content).hexdigest()
    summary["candidate_limit"] = args.candidate_limit
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    (out/"positive.lean").write_text(positive)
    (out/"corrupt.lean").write_text(CORRUPT)
    (out/"baseline_report.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({k:v for k,v in summary.items() if k != "details"}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
