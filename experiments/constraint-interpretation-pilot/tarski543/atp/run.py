import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
AXIOM = "cnf(source,axiom,op(Y,op(Z,op(X,op(Y,Z))))=X)."
HEADER = "import Lean\nuniverse u\nnamespace TarskiATP\nvariable {M : Type u} (op : M → M → M)\n"
HYP = "∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def freeze(t):
    if isinstance(t, str):
        if not re.fullmatch(r"[a-z]", t):
            raise ValueError(f"invalid candidate variable {t}")
        return t
    if isinstance(t, list) and len(t) == 3 and t[0] == "op":
        return ("op", freeze(t[1]), freeze(t[2]))
    if isinstance(t, tuple) and len(t) == 3 and t[0] == "op":
        return ("op", freeze(t[1]), freeze(t[2]))
    raise ValueError(f"invalid candidate term {t}")


def substitute(t, subs):
    if isinstance(t, str):
        return subs.get(t, t)
    return ("op", substitute(t[1], subs), substitute(t[2], subs))


def variables(t):
    if isinstance(t, str):
        return {t}
    return variables(t[1]) | variables(t[2])


def obligations(c):
    zero, neg, add = (freeze(c[k]) for k in ("zero", "neg", "add"))
    if variables(zero) - {"a"} or variables(neg) - {"x", "a"} or variables(add) - {"x", "y", "a"}:
        raise ValueError("candidate term contains a free variable outside its signature")

    def Z(a="a"):
        return substitute(zero, {"a": a})

    def N(x, a="a"):
        return substitute(neg, {"x": x, "a": a})

    def S(x, y, a="a"):
        return substitute(add, {"x": x, "y": y, "a": a})

    x, y, z = "x", "y", "z"
    return {
        "zero_left": (S(Z(), x), x),
        "zero_right": (S(x, Z()), x),
        "inv_left": (S(N(x), x), Z()),
        "inv_right": (S(x, N(x)), Z()),
        "comm": (S(x, y), S(y, x)),
        "assoc": (S(S(x, y), z), S(x, S(y, z))),
        "recovery": (("op", x, y), S(x, N(y))),
        "param_zero": (Z("a"), Z("b")),
        "param_neg": (N(x, "a"), N(x, "b")),
        "param_add": (S(x, y, "a"), S(x, y, "b")),
    }


def tptp(t):
    if isinstance(t, str):
        return t
    return f"op({tptp(t[1])},{tptp(t[2])})"


def lean(t):
    if isinstance(t, str):
        return f"v_{t}" if t[0].isupper() else t
    return f"(op {lean(t[1])} {lean(t[2])})"


def input_problem(eq):
    return f"{AXIOM}\ncnf(goal,negated_conjecture,({tptp(eq[0])}!={tptp(eq[1])})).\n"


def split_top(s):
    out = []
    level = 0
    quote = None
    start = 0
    for i, ch in enumerate(s):
        if quote:
            if ch == quote and (i == 0 or s[i - 1] != "\\"):
                quote = None
        elif ch in "'\"":
            quote = ch
        elif ch in "([":
            level += 1
        elif ch in ")]":
            level -= 1
        elif ch == "," and level == 0:
            out.append(s[start:i].strip())
            start = i + 1
    out.append(s[start:].strip())
    return out


class TermParser:
    def __init__(self, text):
        self.tokens = re.findall(r"[A-Za-z_][A-Za-z_0-9]*|!=|=|[(),]", text)
        self.i = 0
        if "".join(self.tokens) != re.sub(r"\s+", "", text):
            raise ValueError(f"unsupported proof expression: {text}")

    def pop(self):
        tok = self.tokens[self.i]
        self.i += 1
        return tok

    def expect(self, tok):
        got = self.pop()
        if got != tok:
            raise ValueError(f"expected {tok}, got {got}")

    def parse(self):
        x = self.pop()
        if x == "op":
            self.expect("(")
            a = self.parse()
            self.expect(",")
            b = self.parse()
            self.expect(")")
            return ("op", a, b)
        if re.fullmatch(r"[A-Z][A-Za-z0-9_]*|[abxyz]", x):
            return x
        raise ValueError(f"unexpected symbol {x}")

    def equation(self):
        wrapped = self.tokens[0] == "("
        if wrapped:
            self.expect("(")
        a = self.parse()
        self.expect("=")
        b = self.parse()
        if wrapped:
            self.expect(")")
        if self.i != len(self.tokens):
            raise ValueError("not a unit equality")
        return a, b


def positive_units(stdout):
    proof = stdout.split("SZS output start", 1)
    if len(proof) != 2:
        raise ValueError("no ATP proof section")
    section = proof[1].split("SZS output end", 1)[0]
    units, seen = [], set()
    for line in section.splitlines():
        if not line.startswith("cnf("):
            continue
        if not line.endswith(")."):
            raise ValueError("multiline proof clause unsupported")
        fields = split_top(line[4:-2])
        if len(fields) < 3:
            raise ValueError("malformed proof clause")
        name, role, formula = fields[:3]
        if role == "negated_conjecture" or "!=" in formula or "$false" in formula:
            continue
        eq = TermParser(formula).equation()
        if eq not in seen:
            units.append((name, eq))
            seen.add(eq)
    return units


def proof_body(name, goal, units, heartbeat):
    params = sorted(variables(goal[0]) | variables(goal[1]) |
                    {v for _, eq in units for t in eq for v in variables(t) if v[0].islower()})
    binders = "(" + " ".join(params) + " : M)" if params else ""
    target = f"{lean(goal[0])} = {lean(goal[1])}"
    out = [
        f"set_option maxHeartbeats {heartbeat} in",
        f"theorem {name} (h : {HYP}) {binders} : {target} := by",
    ]
    for j, (_, eq) in enumerate(units):
        vs = sorted(v for v in variables(eq[0]) | variables(eq[1]) if v[0].isupper())
        vs = "(" + " ".join(f"v_{v}" for v in vs) + " : M)" if vs else ""
        out.extend([f"  have e{j} {vs} : {lean(eq[0])} = {lean(eq[1])} := by",
                    "    grind only"])
    out.extend(["  grind only", f"#print axioms {name}"])
    return "\n".join(out) + "\n"


def lean_file(bodies):
    return HEADER + "\n".join(bodies) + "\nend TarskiATP\n"


def execute(cmd, timeout):
    st = time.monotonic()
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, timeout=timeout)
        return p.returncode, p.stdout, round(time.monotonic() - st, 4)
    except subprocess.TimeoutExpired as e:
        msg = e.stdout or ""
        if isinstance(msg, bytes):
            msg = msg.decode(errors="replace")
        return 124, msg + "\n[TIMEOUT]\n", round(time.monotonic() - st, 4)
    except OSError as e:
        return 127, str(e), round(time.monotonic() - st, 4)


def e_proof_status(code, log):
    match = re.search(r"SZS status (Unsatisfiable|Theorem)\b", log)
    if code == 0 and match:
        return "PROVED_EXTERNAL"
    if "[TIMEOUT]" in log or re.search(r"SZS status (ResourceOut|Timeout|MemoryOut|GaveUp|Satisfiable|CounterSatisfiable|Unknown)\b", log):
        return "UNKNOWN"
    return "TOOL_ERROR"


def axiom_audit(log, name):
    lines = [l for l in log.splitlines() if re.search(r"'(?:TarskiATP\.)?" + re.escape(name) + r"'", l) and ("axioms:" in l or "does not depend on any axioms" in l)]
    if len(lines) != 1:
        return False
    m = re.search(r"axioms:\s*\[([^]]*)\]", lines[0])
    if not m:
        return "does not depend on any axioms" in lines[0]
    return set(x.strip() for x in m.group(1).split(",") if x.strip()) <= PERMITTED_AXIOMS


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--candidates", type=Path, default=HERE.parent / "synthesis" / "top_candidates.json")
    parser.add_argument("--eprover", default="eprover")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--budget", type=int, default=10)
    parser.add_argument("--lean-budget", type=int, default=15)
    parser.add_argument("--heartbeats", type=int, default=1000000)
    parser.add_argument("--limit", type=int, default=3)
    parser.add_argument("--output-dir", type=Path, default=HERE / "out")
    args = parser.parse_args()
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    candidates_bytes = args.candidates.read_bytes()
    candidates = json.loads(candidates_bytes)[:args.limit]
    ver_code, version, _ = execute([args.eprover, "--version"], 5)
    lean_code, lean_version, _ = execute([args.lean, "--version"], 5)
    if ver_code:
        print("ATP unavailable; execution failures will be TOOL_ERROR")
    if lean_code:
        print("Lean unavailable; external proofs cannot receive kernel status")
    results, traces, certified_bodies = [], {}, []
    certified_names = []
    for c in candidates:
        cid = c["id"]
        if not re.fullmatch(r"candidate[0-9]+", cid):
            raise ValueError("malformed candidate identifier")
        for label, eq in obligations(c).items():
            name = cid + "_" + label
            problem = input_problem(eq)
            pfile = out / (name + ".p")
            pfile.write_text(problem)
            code, transcript, elapsed = execute([args.eprover, "--auto", "--tstp-format",
                                                 "--proof-object=1", "--cpu-limit=" + str(args.budget),
                                                 str(pfile)], args.budget + 5)
            entry = {"candidate": cid, "obligation": label, "status": e_proof_status(code, transcript),
                     "e_exit": code, "e_seconds": elapsed, "proof_units": None}
            trace = {"input": problem, "e_output": transcript}
            baseline = lean_file([proof_body(name + "_direct", eq, [], args.heartbeats)])
            tmp = out / (name + "_direct.lean.tmp")
            tmp.write_text(baseline)
            lcode, llog, ltime = execute([args.lean, str(tmp)], args.lean_budget)
            entry.update(direct_lean=("LEAN_CERTIFIED" if lcode == 0 and axiom_audit(llog, name + "_direct")
                                      else "UNKNOWN"), direct_lean_seconds=ltime)
            trace["direct_lean"] = llog
            tmp.unlink()
            if entry["status"] == "PROVED_EXTERNAL":
                entry["status"] = "PROVED_EXTERNAL"
                try:
                    units = positive_units(transcript)
                    entry["proof_units"] = len(units)
                    body = proof_body(name, eq, units, args.heartbeats)
                    replay = lean_file([body])
                    tmp = out / (name + "_replay.lean.tmp")
                    tmp.write_text(replay)
                    lcode, llog, ltime = execute([args.lean, str(tmp)], args.lean_budget)
                    entry["replay_lean_seconds"] = ltime
                    trace["replay_lean"] = llog
                    if lcode == 0 and axiom_audit(llog, name):
                        entry["status"] = "LEAN_CERTIFIED"
                        certified_bodies.append(body)
                        certified_names.append(name)
                    else:
                        trace["unverified_replay_source"] = replay
                    tmp.unlink()
                except (ValueError, IndexError) as e:
                    entry["replay_error"] = str(e)
            results.append(entry)
            traces[name] = trace
            print(name, entry["status"], "units", entry["proof_units"],
                  "direct", entry["direct_lean"], flush=True)
    generated = out / "Generated.lean"
    if certified_bodies:
        generated.write_text(lean_file(certified_bodies))
        gcode, glog, gtime = execute([args.lean, str(generated)], max(args.lean_budget, len(certified_bodies) * 3))
        aggregate_ok = gcode == 0 and all(axiom_audit(glog, n) for n in certified_names)
    else:
        generated.write_text(lean_file([]))
        gcode, glog, gtime, aggregate_ok = 0, "no verified declarations", 0, True
    if not aggregate_ok:
        generated.rename(out / "GeneratedUnverified.txt")
        raise RuntimeError(f"aggregate Lean verification failed: {glog}")
    corrupt = out / "GeneratedCorrupt.lean"
    corrupt.write_text("import Lean\nexample : (0 : Nat) = 1 := by decide\n")
    ccode, clog, _ = execute([args.lean, str(corrupt)], args.lean_budget)
    if lean_code == 0 and ccode == 0:
        raise RuntimeError("negative control unexpectedly passed")
    report = {"candidate_sha256": hashlib.sha256(candidates_bytes).hexdigest(),
              "candidate_limit": args.limit, "e_version": version.strip(),
              "lean_version": lean_version.strip(), "e_cpu_limit": args.budget,
              "lean_wallclock_limit": args.lean_budget, "lean_heartbeats": args.heartbeats,
              "source": AXIOM, "verified_declarations": certified_names,
              "aggregate_lean": {"ok": aggregate_ok, "log": glog, "seconds": gtime},
              "negative_control": {"expected_failure": ccode != 0, "log": clog},
              "results": results,
              "status_counts": {s: sum(r["status"] == s for r in results)
                                for s in ("LEAN_CERTIFIED", "PROVED_EXTERNAL", "UNKNOWN", "TOOL_ERROR")},
              "direct_lean_certified": sum(r["direct_lean"] == "LEAN_CERTIFIED" for r in results)}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    (out / "traces.json").write_text(json.dumps(traces, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("status_counts", "direct_lean_certified", "aggregate_lean")}, indent=2))


if __name__ == "__main__":
    main()
