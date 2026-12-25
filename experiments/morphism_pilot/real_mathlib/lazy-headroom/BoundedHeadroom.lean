import Mathlib
open Lean Meta Elab Tactic
namespace BoundedHeadroom
set_option maxRecDepth 2048
set_option maxHeartbeats 0

partial def mentions (n : Name) (e : Expr) : Bool :=
  match e with
  | .const m _ => n == m
  | .app f a => mentions n f || mentions n a
  | .lam _ t b _ => mentions n t || mentions n b
  | .forallE _ t b _ => mentions n t || mentions n b
  | .letE _ t v b _ => mentions n t || mentions n v || mentions n b
  | .mdata _ b | .proj _ _ b => mentions n b
  | _ => false

def certify (g : MVarId) : TacticM Expr := g.withContext do
  let xs := (← getLCtx).getFVars
  let p ← instantiateMVars (mkMVar g)
  let t ← instantiateMVars (← g.getType)
  let proof ← instantiateMVars (← mkLambdaFVars xs p)
  let typ ← instantiateMVars (← mkForallFVars xs t)
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars || proof.hasSorry ||
     typ.hasMVar || typ.hasFVar || typ.hasLooseBVars || typ.hasSorry then
    throwError "invalid open search certificate"
  let levels := (Lean.collectLevelParams (Lean.collectLevelParams {} typ) proof).params.toList
  let decl : Declaration := .thmDecl {name := `BoundedHeadroom.certificate, levelParams := levels, type := typ, value := proof}
  match (← getEnv).toKernelEnv.addDeclCore 0 4096 decl none with
  | .ok _ => pure proof
  | .error _ => throwError "kernel rejected search certificate"



structure Stats where
  attempts : Nat := 0
  rejected : Nat := 0
  expanded : Nat := 0
  depthFrontiers : Nat := 0
  certified : Nat := 0
  sourceCertified : Nat := 0
  firstAt : Nat := 0
  firstSourceAt : Nat := 0
  minDepth : Nat := 0
  minSourceDepth : Nat := 0
  minPathHB : Nat := 0
  certificateFailures : Nat := 0
  capHit : Bool := false

def lower (old v : Nat) : Nat := if old == 0 then v else min old v

def bank (source : Syntax) : TacticM (Array Syntax) := do
  let sourceId : TSyntax `ident := ⟨source⟩
  return #[← `(tactic| assumption), ← `(tactic| rfl), ← `(tactic| intro),
    ← `(tactic| constructor), ← `(tactic| left), ← `(tactic| right),
    ← `(tactic| casesm _ ∧ _), ← `(tactic| casesm _ ∨ _),
    ← `(tactic| symm), ← `(tactic| apply $sourceId:ident)]

partial def exhaust (tactics : Array Syntax) (root : MVarId) (source : Name)
    (s : IO.Ref Stats) (depth limit used pathHB : Nat) : TacticM Unit := do
  let gs ← getUnsolvedGoals
  if gs.isEmpty then
    let h ← IO.getNumHeartbeats
    try
      let p ← certify root
      let c ← IO.getNumHeartbeats
      let yes := mentions source p
      s.modify fun q => { q with
        certified := q.certified + 1
        sourceCertified := q.sourceCertified + (if yes then 1 else 0)
        firstAt := if q.certified == 0 then q.attempts else q.firstAt
        firstSourceAt := if yes && q.sourceCertified == 0 then q.attempts else q.firstSourceAt
        minDepth := lower q.minDepth used
        minSourceDepth := if yes then lower q.minSourceDepth used else q.minSourceDepth
        minPathHB := lower q.minPathHB (pathHB + c - h) }
    catch _ =>
      s.modify fun q => {q with certificateFailures := q.certificateFailures+1}
    return
  if depth == 0 then
    s.modify fun q => {q with depthFrontiers := q.depthFrontiers+1}
    return
  s.modify fun q => {q with expanded := q.expanded+1}
  let origin ← Tactic.saveState
  for tac in tactics do
    if (← s.get).attempts >= limit then
      s.modify fun q => {q with capHit := true}
      break
    origin.restore
    s.modify fun q => {q with attempts := q.attempts+1}
    let h ← IO.getNumHeartbeats
    let ok ← try
      evalTactic tac
      pure true
    catch _ =>
      s.modify fun q => {q with rejected := q.rejected+1}
      pure false
    let c ← IO.getNumHeartbeats
    if ok then
      exhaust tactics root source s (depth-1) limit (used+1) (pathHB+c-h)
  origin.restore

elab "bounded_headroom " id:str source:ident : tactic => do
  let root ← getMainGoal
  let origin ← Tactic.saveState
  let tactics ← bank source
  for (d,limit) in [(2,500),(4,2200)] do
    origin.restore
    let s ← IO.mkRef ({} : Stats)
    let h ← IO.getNumHeartbeats
    let t ← IO.monoMsNow
    exhaust tactics root source.getId s d limit 0 0
    let q ← s.get
    let c ← IO.getNumHeartbeats
    let elapsed ← IO.monoMsNow
    IO.println s!"HEADROOM {id.getString} {d} {limit} {q.attempts} {q.rejected} {q.expanded} {q.depthFrontiers} {q.certified} {q.sourceCertified} {q.firstAt} {q.firstSourceAt} {q.minDepth} {q.minSourceDepth} {q.minPathHB} {q.certificateFailures} {q.capHit} {c-h} {elapsed-t}"
  origin.restore
end BoundedHeadroom
set_option maxHeartbeats 0

example {α β : Type} (f : α → β) (s t : Set α) :
    {y | ∃ x ∈ s ∪ t, f x = y} = f '' s ∪ f '' t := by
  bounded_headroom "image_union" Set.image_union
  exact Set.image_union f s t

example {α β : Type} (f : α → β) (s t : Set β) :
    {x | f x ∈ s ∩ t} = f ⁻¹' s ∩ f ⁻¹' t := by
  bounded_headroom "preimage_inter" Set.preimage_inter
  rfl

example {α β γ : Type} (f : β → γ) (g : α → β)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ x y, f (g x) = f (g y) → x = y := by
  bounded_headroom "injective_composition" Function.Injective.comp
  exact hf.comp hg

example {α : Type} (p q r : Set α) :
    p ∩ (q ∪ r) = (p ∩ q) ∪ (p ∩ r) := by
  bounded_headroom "set_distribution" Set.inter_union_distrib_left
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

-- Hidden carrier synthesis negative-control: this grammar has no
-- constructor for a cross-sort relation, so a depth/cap failure is expected.
example {R C : Type} (M : R → C → Prop) :
    ∃ A : R ⊕ C → R ⊕ C → Prop,
      (∀ a b, A a b → A b a) ∧ (∀ a, ¬ A a a) ∧ ∀ r c, A (Sum.inl r) (Sum.inr c) ↔ M r c := by
  bounded_headroom "hidden_sum_relation" Set.image_union
  let A : R ⊕ C → R ⊕ C → Prop := fun x y =>
    match x, y with
    | Sum.inl r, Sum.inr c => M r c
    | Sum.inr c, Sum.inl r => M r c
    | _, _ => False
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> exact h
  · intro a h
    cases a <;> exact h
  · intro r c
    rfl
