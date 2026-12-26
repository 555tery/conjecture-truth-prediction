import Mathlib

open Lean Meta Elab Tactic

namespace LazyPreaction

set_option maxRecDepth 2048

def headName (e : Expr) : Name :=
  match e.getAppFn with
  | .const n _ => n
  | _ => .anonymous

def isForallExpr (e : Expr) : Bool :=
  match e with
  | .forallE .. => true
  | _ => false

partial def mentions (e : Expr) (pred : Name → Bool) : Bool :=
  match e with
  | .const n _ => pred n
  | .app f a => mentions f pred || mentions a pred
  | .lam _ t b _ | .forallE _ t b _ => mentions t pred || mentions b pred
  | .letE _ t v b _ => mentions t pred || mentions v pred || mentions b pred
  | .mdata _ b | .proj _ _ b => mentions b pred
  | _ => false

def isSetConst (n : Name) : Bool :=
  n.toString.startsWith "Set." || n == `Membership.mem

def isMulConst (n : Name) : Bool :=
  n == `HMul.hMul || n == `Mul.mul

def features : TacticM (Array Int) := do
  let gs ← getUnsolvedGoals
  if gs.isEmpty then return Array.replicate 10 0
  gs.head!.withContext do
    let t ← instantiateMVars (← gs.head!.getType)
    let mut eq := false
    let mut andLocal := false
    let mut orLocal := false
    let mut set := mentions t isSetConst
    let mut mul := mentions t isMulConst
    for d in ← getLCtx do
      let ty ← instantiateMVars d.type
      eq := eq || ty == t
      andLocal := andLocal || headName ty == `And
      orLocal := orLocal || headName ty == `Or
      set := set || mentions ty isSetConst
      mul := mul || mentions ty isMulConst
    return #[if isForallExpr t then 1 else 0, if headName t == `And then 1 else 0,
      if headName t == `Or then 1 else 0, if headName t == `Eq then 1 else 0,
      if eq then 1 else 0, if andLocal then 1 else 0, if orLocal then 1 else 0,
      if set then 1 else 0, if mul then 1 else 0, if gs.length > 1 then 1 else 0]

def bank : TacticM (Array Syntax) := do
  return #[← `(tactic| intro), ← `(tactic| constructor), ← `(tactic| left),
    ← `(tactic| right), ← `(tactic| assumption), ← `(tactic| rfl),
    ← `(tactic| symm), ← `(tactic| contradiction), ← `(tactic| casesm _ ∧ _),
    ← `(tactic| casesm _ ∨ _), ← `(tactic| simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff] at *),
    ← `(tactic| simp only [mul_assoc, mul_one, one_mul] at *)]

end LazyPreaction
