#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 - <<'PY'
import json, os, pathlib, re, shutil, subprocess, tempfile, time
sources = {"Exact.lean":"import Lean\nuniverse u\n\nstructure GroupData (X : Type u) where\n  one : X\n  mul : X → X → X\n  inv : X → X\n  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)\n  oneLeft : ∀ x, mul one x = x\n  oneRight : ∀ x, mul x one = x\n  invLeft : ∀ x, mul (inv x) x = one\n  invRight : ∀ x, mul x (inv x) = one\n\ndef FiniteCarrier (X : Type u) : Prop :=\n  ∃ n : Nat, ∃ f : X → Fin n, ∀ x y, f x = f y → x = y\n\ninductive GTerm where\n  | var : Nat → GTerm\n  | one : GTerm\n  | mul : GTerm → GTerm → GTerm\n  | inv : GTerm → GTerm\n\ndef evalG (g : GroupData X) (a : Nat → X) : GTerm → X\n  | .var i => a i\n  | .one => g.one\n  | .mul x y => g.mul (evalG g a x) (evalG g a y)\n  | .inv x => g.inv (evalG g a x)\n\ndef GIdentity := GTerm × GTerm\ndef GHolds (g : GroupData X) (w : GIdentity) : Prop :=\n  ∀ a : Nat → X, evalG g a w.1 = evalG g a w.2\n\ndef gpow (g : GroupData X) (x : X) : Nat → X\n  | 0 => g.one\n  | n+1 => g.mul (gpow g x n) x\n\ndef GExponent (g : GroupData X) (n : Nat) : Prop :=\n  ∀ x, gpow g x n = g.one\n\ndef GroupGap : Prop :=\n  ∃ n : Nat, n > 0 ∧ ∃ w : GIdentity,\n    (∀ (X : Type u) (g : GroupData X),\n      FiniteCarrier X → GExponent g n → GHolds g w) ∧\n    (∃ (X : Type u) (g : GroupData X), GExponent g n ∧ ¬ GHolds g w)\n\nstructure SolutionData (X : Type u) where\n  nonempty : Nonempty X\n  l : X → X → X\n  r : X → X → X\n  li : X → X → X\n  ri : X → X → X\n  p : X → X → X\n  q : X → X → X\n  lLeft : ∀ x y, li x (l x y) = y\n  lRight : ∀ x y, l x (li x y) = y\n  rLeft : ∀ x y, ri (r x y) y = x\n  rRight : ∀ x y, r (ri x y) y = x\n  pLeft : ∀ x y, p (l x y) (r x y) = x\n  qLeft : ∀ x y, q (l x y) (r x y) = y\n  pRight : ∀ x y, l (p x y) (q x y) = x\n  qRight : ∀ x y, r (p x y) (q x y) = y\n  braid1 : ∀ x y z, l (l x y) (l (r x y) z) = l x (l y z)\n  braid2 : ∀ x y z, r (l x y) (l (r x y) z) =\n    l (r x (l y z)) (r y z)\n  braid3 : ∀ x y z, r (r x y) z = r (r x (l y z)) (r y z)\n\ninductive YTerm where\n  | var : Nat → YTerm\n  | l : YTerm → YTerm → YTerm\n  | r : YTerm → YTerm → YTerm\n  | li : YTerm → YTerm → YTerm\n  | ri : YTerm → YTerm → YTerm\n  | p : YTerm → YTerm → YTerm\n  | q : YTerm → YTerm → YTerm\n\ndef evalY (s : SolutionData X) (a : Nat → X) : YTerm → X\n  | .var i => a i\n  | .l x y => s.l (evalY s a x) (evalY s a y)\n  | .r x y => s.r (evalY s a x) (evalY s a y)\n  | .li x y => s.li (evalY s a x) (evalY s a y)\n  | .ri x y => s.ri (evalY s a x) (evalY s a y)\n  | .p x y => s.p (evalY s a x) (evalY s a y)\n  | .q x y => s.q (evalY s a x) (evalY s a y)\n\ndef YIdentity := YTerm × YTerm\ndef YHolds (s : SolutionData X) (w : YIdentity) : Prop :=\n  ∀ a : Nat → X, evalY s a w.1 = evalY s a w.2\n\ndef MemberV (s : SolutionData X) (E : YIdentity → Prop) : Prop :=\n  ∀ w, E w → YHolds s w\n\ndef YGap : Prop :=\n  ∃ (E : YIdentity → Prop) (w : YIdentity),\n    (∀ (X : Type u) (s : SolutionData X),\n      FiniteCarrier X → MemberV s E → YHolds s w) ∧\n    (∃ (X : Type u) (s : SolutionData X), MemberV s E ∧ ¬ YHolds s w)\n\nstructure RackData (X : Type u) where\n  op : X → X → X\n  div : X → X → X\n  invLeft : ∀ x y, div (op x y) y = x\n  invRight : ∀ x y, op (div x y) y = x\n  selfDistrib : ∀ x y z, op (op x y) z = op (op x z) (op y z)\n\nstructure BraceData (X : Type u) where\n  add : GroupData X\n  mul : GroupData X\n  sameOne : add.one = mul.one\n  distrib : ∀ x y z, mul.mul x (add.mul y z) =\n    add.mul (add.mul (mul.mul x y) (add.inv x)) (mul.mul x z)\n\n#check GroupGap\n#check YGap\n","group_cancel.p":"fof(assoc,axiom,![X,Y,Z]: m(m(X,Y),Z)=m(X,m(Y,Z))).\nfof(left_id,axiom,![X]:m(e,X)=X).\nfof(right_id,axiom,![X]:m(X,e)=X).\nfof(left_inv,axiom,![X]:m(i(X),X)=e).\nfof(right_inv,axiom,![X]:m(X,i(X))=e).\nfof(left_cancel,conjecture,![X,Y,Z]:(m(X,Y)=m(X,Z)=>Y=Z)).\n","solution_injective.p":"fof(lleft,axiom,![X,Y]:li(X,l(X,Y))=Y).\nfof(lright,axiom,![X,Y]:l(X,li(X,Y))=Y).\nfof(rleft,axiom,![X,Y]:ri(r(X,Y),Y)=X).\nfof(rright,axiom,![X,Y]:r(ri(X,Y),Y)=X).\nfof(pleft,axiom,![X,Y]:p(l(X,Y),r(X,Y))=X).\nfof(qleft,axiom,![X,Y]:q(l(X,Y),r(X,Y))=Y).\nfof(pright,axiom,![X,Y]:l(p(X,Y),q(X,Y))=X).\nfof(qright,axiom,![X,Y]:r(p(X,Y),q(X,Y))=Y).\nfof(braid1,axiom,![X,Y,Z]:l(l(X,Y),l(r(X,Y),Z))=l(X,l(Y,Z))).\nfof(braid2,axiom,![X,Y,Z]:r(l(X,Y),l(r(X,Y),Z))=l(r(X,l(Y,Z)),r(Y,Z))).\nfof(braid3,axiom,![X,Y,Z]:r(r(X,Y),Z)=r(r(X,l(Y,Z)),r(Y,Z))).\nfof(bijective_injective,conjecture,![A,B,C,D]:((l(A,B)=l(C,D)&r(A,B)=r(C,D))=>(A=C&B=D))).\n","opaque_gap.p":"% Opaque reification diagnostic ONLY: predicates are not definitions.\nfof(source_gap,axiom,?[N,W,G]:(group(G)&exp_bound(G,N)&~g_holds(G,W)&\n  ![F]:((group(F)&finite(F)&exp_bound(F,N))=>g_holds(F,W)))).\nfof(target_gap,conjecture,?[V,I,Y]:(equational(V)&solution(Y)&member(Y,V)&~y_holds(Y,I)&\n  ![F]:((solution(F)&finite(F)&member(F,V))=>y_holds(F,I)))).\n"}
out = pathlib.Path(__file__).resolve().parent if '__file__' in globals() and __file__ != '<stdin>' else pathlib.Path.cwd()
report = {"status":"UNKNOWN","full_target_closed":False,"source_scope":"group axioms, gap premise, direct YBE definitions; no interpretation witness or transfer lemma", "e": {}, "lean":{}, "theorem_manifest":[]}
def run(args, timeout=60):
    t = time.monotonic()
    try:
        p = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        return {"exit":p.returncode,"seconds":round(time.monotonic()-t,3),"stdout":p.stdout,"argv":args}
    except subprocess.TimeoutExpired as e:
        s = e.stdout or ""
        if isinstance(s, bytes): s=s.decode(errors="replace")
        return {"exit":124,"seconds":round(time.monotonic()-t,3),"stdout":s,"argv":args}
    except OSError as e:
        return {"exit":127,"seconds":round(time.monotonic()-t,3),"stdout":str(e),"argv":args}
with tempfile.TemporaryDirectory() as td:
    root=pathlib.Path(td)
    for name,s in sources.items():
        (root/name).write_text(s)
    if shutil.which("eprover"):
        report["e"]["version"] = run(["eprover","--version"])
        for name in ("group_cancel.p","solution_injective.p","opaque_gap.p"):
            result=run(["eprover","--auto","--cpu-limit=20","--tstp-format",str(root/name)],timeout=28)
            m=re.search(r"SZS status\s+(\w+)",result["stdout"])
            result["szs"] = m.group(1) if m else "NO_STATUS"
            result["scope"] = "opaque abstraction diagnostic, not a refutation" if name=="opaque_gap.p" else "local faithful control, not target"
            report["e"][name] = result
        report["e"]["full_goal"] = "NOT_DIRECTLY_EXPRESSIBLE: arbitrary terms, equational classes, finiteness and model quantification require reified model semantics/set theory; no such interpretation or finite witness supplied"
    else:
        report["e"]["version"]={"exit":127,"stdout":"eprover missing"}
    if shutil.which("lean"):
        report["lean"]["version"]=run(["lean","--version"])
        report["lean"]["definitions"]=run(["lean",str(root/"Exact.lean")], timeout=30)
        if report["lean"]["definitions"]["exit"]==0:
            for label, tactic in [("elimination","solve_by_elim"),("exact_search","exact?"),("grind","grind")]:
                path=root/(label+".lean")
                path.write_text(sources["Exact.lean"]+"\nset_option maxHeartbeats 200000 in\ntheorem atp_attempt (premise : GroupGap.{0}) : YGap.{0} := by\n  "+tactic+"\n#print axioms atp_attempt\n")
                result=run(["lean",str(path)],timeout=40)
                msg=result["stdout"]
                result["proof_status"]="PROVED" if result["exit"]==0 and "sorryAx" not in msg and ("depends on axioms" in msg or "does not depend on any axioms" in msg) else ("TIME_LIMIT" if result["exit"]==124 or "heartbeat" in msg else ("UNRESOLVED" if any(x in msg.lower() for x in ("unsolved goals", "failed to solve", "could not solve", "unable to solve", "failed to find", "`exact?` could not close the goal", "`grind` has failed", "error: failed\n", "grind failed", "solve_by_elim failed", "no relevant lemmas")) else "ERROR"))
                report["lean"][label]=result
                if result["proof_status"]=="PROVED":
                    report["status"]="PROVED"
                    report["full_target_closed"]=True
                    report["theorem_manifest"].append("atp_attempt (premise : GroupGap.{0}) : YGap.{0}")
                    break
        else:
            report["lean"]["full_goal"]="DEFINITION_ERROR"
    else:
        report["lean"]["version"]={"exit":127,"stdout":"lean missing"}
    # A run lacking either successful control or all intended exact proof attempts
    # must remain an infrastructure error, not an empirical UNKNOWN.
    if report["status"]!="PROVED":
        controls=all(report["e"].get(k,{}).get("szs")=="Theorem" for k in ("group_cancel.p","solution_injective.p"))
        lean_ok=report["lean"].get("definitions",{}).get("exit")==0
        attempts=all(report["lean"].get(k,{}).get("proof_status") in ("UNRESOLVED","TIME_LIMIT") for k in ("elimination","exact_search","grind"))
        report["status"]="UNKNOWN" if controls and lean_ok and attempts else "ERROR"
(out/"atp-report.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
raise SystemExit(1 if report["status"]=="ERROR" else 0)

PY
