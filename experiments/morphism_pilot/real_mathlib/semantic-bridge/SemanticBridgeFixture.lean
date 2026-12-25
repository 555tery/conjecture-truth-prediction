import Mathlib

namespace SemanticBridgeFixture
open Set
universe u

theorem source_inter_comm (p q : Prop) : (p ∧ q) ↔ (q ∧ p) := by
  classical
  tauto

theorem target_inter_comm {α : Type u} (s t : Set α) : s ∩ t = t ∩ s := by
  ext x
  exact source_inter_comm (x ∈ s) (x ∈ t)

#print axioms target_inter_comm

theorem source_union_assoc (p q r : Prop) : ((p ∨ q) ∨ r) ↔ (p ∨ (q ∨ r)) := by
  classical
  tauto

theorem target_union_assoc {α : Type u} (s t u : Set α) : (s ∪ t) ∪ u = s ∪ (t ∪ u) := by
  ext x
  exact source_union_assoc (x ∈ s) (x ∈ t) (x ∈ u)

#print axioms target_union_assoc

theorem source_inter_distrib (p q r : Prop) : (p ∧ (q ∨ r)) ↔ ((p ∧ q) ∨ (p ∧ r)) := by
  classical
  tauto

theorem target_inter_distrib {α : Type u} (s t u : Set α) : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by
  ext x
  exact source_inter_distrib (x ∈ s) (x ∈ t) (x ∈ u)

#print axioms target_inter_distrib

theorem source_absorption_union (p q : Prop) : (p ∨ (p ∧ q)) ↔ p := by
  classical
  tauto

theorem target_absorption_union {α : Type u} (s t : Set α) : s ∪ (s ∩ t) = s := by
  ext x
  exact source_absorption_union (x ∈ s) (x ∈ t)

#print axioms target_absorption_union

theorem source_diff_empty (p : Prop) : (p ∧ ¬ p) ↔ False := by
  classical
  tauto

theorem target_diff_empty {α : Type u} (s : Set α) : s \ s = ∅ := by
  ext x
  exact source_diff_empty (x ∈ s)

#print axioms target_diff_empty

theorem source_de_morgan (p q : Prop) : ¬ (p ∨ q) ↔ (¬ p ∧ ¬ q) := by
  classical
  tauto

theorem target_de_morgan {α : Type u} (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ := by
  ext x
  exact source_de_morgan (x ∈ s) (x ∈ t)

#print axioms target_de_morgan

theorem source_double_neg (p : Prop) : ¬ ¬ p ↔ p := by
  classical
  tauto

theorem target_double_neg {α : Type u} (s : Set α) : sᶜᶜ = s := by
  ext x
  exact source_double_neg (x ∈ s)

#print axioms target_double_neg

theorem source_diff_inter (p q r : Prop) : (p ∧ ¬ (q ∧ r)) ↔ ((p ∧ ¬ q) ∨ (p ∧ ¬ r)) := by
  classical
  tauto

theorem target_diff_inter {α : Type u} (s t u : Set α) : s \ (t ∩ u) = (s \ t) ∪ (s \ u) := by
  ext x
  exact source_diff_inter (x ∈ s) (x ∈ t) (x ∈ u)

#print axioms target_diff_inter

theorem source_union_idem (p : Prop) : (p ∨ p) ↔ p := by
  classical
  tauto

theorem target_union_idem {α : Type u} (s : Set α) : s ∪ s = s := by
  ext x
  exact source_union_idem (x ∈ s)

#print axioms target_union_idem

theorem source_inter_diff (p q r : Prop) : ((p ∧ ¬ q) ∧ r) ↔ ((p ∧ r) ∧ ¬ q) := by
  classical
  tauto

theorem target_inter_diff {α : Type u} (s t u : Set α) : (s \ t) ∩ u = (s ∩ u) \ t := by
  ext x
  exact source_inter_diff (x ∈ s) (x ∈ t) (x ∈ u)

#print axioms target_inter_diff

end SemanticBridgeFixture
