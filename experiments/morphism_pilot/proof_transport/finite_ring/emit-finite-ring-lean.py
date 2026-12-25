
import argparse,json,hashlib,importlib.util
from pathlib import Path
p=Path(__file__).with_name("finite-ring-matrix-interpretations.py");spec=importlib.util.spec_from_file_location("rep",p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def emit(case,method):
 S=case["config"]["source"];q=S["cardinality"];n=case["config"]["n"];I=case["witness"]["imageTable"];k=S["transportPower"];one=S["one"]
 add=[a^b for a in range(q)for b in range(q)];mul=[m.smul(a,b,S)for a in range(q)for b in range(q)]
 def arr(v):return "["+",".join(map(str,v))+"]"
 return f'''import Mathlib
set_option maxHeartbeats 0
namespace FiniteRep
abbrev Src := Fin {q}
abbrev Tgt := Matrix (Fin {n}) (Fin {n}) (ZMod 2)
def srcOfNat (x : Nat) : Src := ⟨x % {q}, Nat.mod_lt _ (by decide)⟩
def srcZero : Src := ⟨0, by decide⟩
def srcOne : Src := ⟨{one}, by decide⟩
def addTable : List Nat := {arr(add)}
def mulTable : List Nat := {arr(mul)}
def imageTable : List Nat := {arr(I)}
def srcAdd (a b : Src) : Src := srcOfNat (addTable.getD (a.val * {q} + b.val) 0)
def srcMul (a b : Src) : Src := srcOfNat (mulTable.getD (a.val * {q} + b.val) 0)
def targetMatrix (b : Nat) : Tgt := fun i j =>
  (((b / (2 ^ (i.val * {n} + j.val))) % 2 : Nat) : ZMod 2)
def candidate (a : Src) : Tgt := targetMatrix (imageTable.getD a.val 0)
structure CertifiedInterpretation where
  map : Src → Tgt
  map_zero : map srcZero = 0
  map_one : map srcOne = 1
  map_add : ∀ a b, map (srcAdd a b) = map a + map b
  map_mul : ∀ a b, map (srcMul a b) = map a * map b
  injective : Function.Injective map
def certificate : CertifiedInterpretation where
  map := candidate
  map_zero := by {method}
  map_one := by {method}
  map_add := by {method}
  map_mul := by {method}
  injective := by {method}
def srcPow (a : Src) : Nat → Src
  | 0 => srcOne
  | j+1 => srcMul (srcPow a j) a
theorem map_spow (h : CertifiedInterpretation) (a : Src) (j : Nat) :
    h.map (srcPow a j) = h.map a ^ j := by
  induction j with
  | zero => simpa [srcPow] using h.map_one
  | succ j ih => rw [srcPow, h.map_mul, ih, pow_succ]
theorem sourceLaw : ∀ a : Src, srcPow (srcAdd (srcMul a a) a) {k} = srcZero := by {method}
theorem transported (h : CertifiedInterpretation) (a : Src) :
    (h.map a * h.map a + h.map a) ^ {k} = 0 := by
  calc
    (h.map a * h.map a + h.map a) ^ {k} =
        h.map (srcPow (srcAdd (srcMul a a) a) {k}) := by
          rw [map_spow, h.map_add, h.map_mul]
    _ = h.map srcZero := congrArg h.map (sourceLaw a)
    _ = 0 := h.map_zero
theorem discovered (a : Src) : (candidate a * candidate a + candidate a) ^ {k} = 0 :=
  transported certificate a
#print axioms certificate
#print axioms sourceLaw
#print axioms transported
#print axioms discovered
end FiniteRep
'''
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("root",type=Path);a.add_argument("out",type=Path);a.add_argument("--method",choices=["decide","native_decide"],default="native_decide");q=a.parse_args();q.out.mkdir(parents=True,exist_ok=True)
 report=[]
 for split in ["train","validation"]:
  F=json.loads((q.root/split/"LABEL_MANIFEST.json").read_text())
  for c in F["cases"]:
   if c["witness"] is None:continue
   f=q.out/(c["id"]+".lean");f.write_text(emit(c,q.method));report.append({"id":c["id"],"split":split,"path":str(f),"sha256":hashlib.sha256(f.read_bytes()).hexdigest(),"proofMethod":q.method,"scope":"All-source-pair finite ring map certificate and abstract power-law transport. Native decision proof method requires Lean.ofReduceBool trust; report #print axioms, do not claim pure kernel reduction."})
 (q.out/"MANIFEST.json").write_text(json.dumps(report,indent=2)+"\n")
 print(len(report),"certificate files")

