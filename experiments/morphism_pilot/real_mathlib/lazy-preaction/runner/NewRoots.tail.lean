set_option maxHeartbeats 0

example (s t u : Set Int) : s ∩ t ∩ u ⊆ t ∩ s := by
  compare_lazy_preaction "set_triple_reorder"
  intro x h
  exact ⟨h.1.2,h.1.1⟩

example (s t : Set Int) : s ∩ t ⊆ t ∪ s := by
  compare_lazy_preaction "set_inter_to_union"
  intro x h
  exact Or.inl h.2

example (s t : Set Int) : s ∪ t ⊆ t ∪ s := by
  compare_lazy_preaction "set_union_swap"
  intro x h
  exact Or.elim h Or.inr Or.inl

example (s t : Set Int) : s ∩ t ⊆ s := by
  compare_lazy_preaction "set_inter_projection"
  intro x h
  exact h.1

example {R : Type} [Ring R] (a b c : R) :
    (a * b) * (c * 1) = a * (b * c) ∧ 1 * (b * c) = b * c := by
  compare_lazy_preaction "ring_assoc_units"
  simp [mul_assoc]

example {R : Type} [Ring R] (a b c : R) :
    a = b → b = c → (1 * b = a) ∧ (b * 1 = c) := by
  compare_lazy_preaction "ring_chain_units"
  intro h k
  simp [h,k]

example {R : Type} [Ring R] (a b : R) :
    a = b → (1 * a = b) ∨ (1 * b = a) := by
  compare_lazy_preaction "ring_or_eq"
  intro h
  exact Or.inl (by simpa using h)

example {V : Type} (g : SimpleGraph V) (a b c : V) :
    g.Adj a b ∧ g.Adj b c → g.Adj b c ∧ g.Adj a b := by
  compare_lazy_preaction "graph_adj_pair"
  intro h
  exact ⟨h.2,h.1⟩

example {V : Type} (g : SimpleGraph V) (a b c : V) :
    g.Adj a b ∨ g.Adj b c → g.Adj b c ∨ g.Adj a b := by
  compare_lazy_preaction "graph_adj_disjunction"
  intro h
  exact Or.elim h Or.inr Or.inl

example {V : Type} (g : SimpleGraph V) (a b c : V) :
    g.Adj a b → g.Adj b c → (g.Adj b c ∧ g.Adj a b) ∨ g.Adj a c := by
  compare_lazy_preaction "graph_adj_nested"
  intro h k
  exact Or.inl ⟨k,h⟩

example {G : Type} [Group G] (H K : Subgroup G) (x y : G) :
    x ∈ H ∧ y ∈ K → (y ∈ K ∨ x ∈ H) ∧ x ∈ H := by
  compare_lazy_preaction "subgroup_member_nested"
  intro h
  exact ⟨Or.inl h.2,h.1⟩

example {G : Type} [Group G] (H K : Subgroup G) (x : G) :
    x ∈ H → x ∈ K → (x ∈ H ∧ x ∈ K) ∧ (x ∈ K ∨ x ∈ H) := by
  compare_lazy_preaction "subgroup_membership_bundle"
  intro h k
  exact ⟨⟨h,k⟩,Or.inl k⟩
