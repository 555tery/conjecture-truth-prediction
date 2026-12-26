set_option maxHeartbeats 0

example (A B C D : Prop) : A ∧ (B ∧ (C ∧ D)) → D ∧ (B ∧ A) := by
  compare_lazy_preaction "nested_conj"
  tauto
example (A B C : Prop) : (A ∨ B) ∧ C → (C ∧ B) ∨ (C ∧ A) := by
  compare_lazy_preaction "nested_disj"
  tauto
example (A B C D : Prop) : (A ∧ B) ∨ (C ∧ D) → (B ∨ D) ∧ (A ∨ C) := by
  compare_lazy_preaction "disj_conj"
  tauto
example (A B C : Prop) : (A ∧ B) ∨ C → (B ∨ C) ∧ (A ∨ C) := by
  compare_lazy_preaction "nested_cases"
  tauto
example (A B C : Prop) : A → B → C → (B ∧ C) ∧ (A ∨ B) := by
  compare_lazy_preaction "nested_intro"
  tauto
example (A B : Prop) : A ∧ (B ∨ A) → (A ∧ B) ∨ (A ∧ A) := by
  compare_lazy_preaction "dup_case"
  tauto
example (s t u : Set Nat) : (s ∩ t) ∩ u ⊆ (u ∩ s) ∪ t := by
  compare_lazy_preaction "set_reorder"
  intro x hx
  exact Or.inl ⟨hx.2,hx.1.1⟩
example (s t u : Set Nat) : (s ∪ t) ∩ u ⊆ (u ∩ t) ∪ (u ∩ s) := by
  compare_lazy_preaction "set_case"
  intro x hx
  rcases hx.1 with h | h
  · exact Or.inr ⟨hx.2,h⟩
  · exact Or.inl ⟨hx.2,h⟩
example (s t u : Set Nat) : s ∩ (t ∪ u) ⊆ (s ∩ u) ∪ (s ∩ t) := by
  compare_lazy_preaction "set_distribution"
  intro x hx
  rcases hx.2 with h | h
  · exact Or.inr ⟨hx.1,h⟩
  · exact Or.inl ⟨hx.1,h⟩
example {G : Type} [Group G] (a b : G) : a = b → (a * 1 = b) ∧ (1 * b = a) := by
  compare_lazy_preaction "group_eq"
  intro h
  simp [h]
example {G : Type} [Group G] (a b c : G) :
    a = b → b = c → (a * 1 = b) ∧ (1 * c = b) := by
  compare_lazy_preaction "group_chain"
  intro h₁ h₂
  constructor
  · simpa using h₁
  · simpa using h₂.symm
example {G : Type} [Group G] (a b c : G) :
    ((a*b)*c)*1 = a*(b*c) ∧ 1*(a*b) = a*b := by
  compare_lazy_preaction "group_assoc"
  simp [mul_assoc]
