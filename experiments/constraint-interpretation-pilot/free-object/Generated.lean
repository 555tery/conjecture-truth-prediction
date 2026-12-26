import Lean

namespace FreeObjectPilot

universe u v
variable {A : Type u} {B : Type v}

structure JoinBot (B : Type v) where
  join : B → B → B
  bot : B
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  comm : ∀ a b, join a b = join b a
  idem : ∀ a, join a a = a
  leftId : ∀ a, join bot a = a

def mem (a : A) : List A → Prop
  | [] => False
  | b :: bs => a = b ∨ mem a bs

def same (l r : List A) : Prop := ∀ a, mem a l ↔ mem a r

def listSetoid (A : Type u) : Setoid (List A) where
  r := same
  iseqv := ⟨fun _ _ => Iff.rfl, fun h a => (h a).symm, fun h k a => (h a).trans (k a)⟩

abbrev Free (A : Type u) := Quotient (listSetoid A)

def ofList (l : List A) : Free A := Quotient.mk _ l

def gen (a : A) : Free A := ofList [a]

def bottom : Free A := ofList []

def joinTerm (x y : List A) : List A := (x ++ y)

theorem mem_append (a : A) (l r : List A) :
    mem a (l ++ r) ↔ mem a l ∨ mem a r := by
  induction l with
  | nil => simp [mem]
  | cons h t ih => simp [mem, ih, or_assoc]

theorem join_respects {l l' r r' : List A} (hl : same l l') (hr : same r r') :
    same (joinTerm l r) (joinTerm l' r') := by
  intro a
  unfold joinTerm
  rw [mem_append, mem_append, hl a, hr a]

def joinLeft (l : List A) (r : Free A) : Free A :=
  Quotient.liftOn r (fun x => ofList (joinTerm l x))
    (by intro a b h; exact Quotient.sound (join_respects (fun _ => Iff.rfl) h))

def join (q r : Free A) : Free A :=
  Quotient.liftOn q (fun l => joinLeft l r) (by
    intro a b h
    refine Quotient.inductionOn r ?_
    intro x
    exact Quotient.sound (join_respects h (fun _ => Iff.rfl)))

theorem join_comm (q r : Free A) : join q r = join r q := by
  refine Quotient.inductionOn q ?_
  intro a
  refine Quotient.inductionOn r ?_
  intro b
  change ofList (a ++ b) = ofList (b ++ a)
  apply Quotient.sound
  intro x
  simp [mem_append, or_comm]

theorem join_assoc (q r s : Free A) : join (join q r) s = join q (join r s) := by
  refine Quotient.inductionOn q ?_
  intro a
  refine Quotient.inductionOn r ?_
  intro b
  refine Quotient.inductionOn s ?_
  intro c
  change ofList ((a ++ b) ++ c) = ofList (a ++ (b ++ c))
  rw [List.append_assoc]

theorem join_idem (q : Free A) : join q q = q := by
  refine Quotient.inductionOn q ?_
  intro a
  change ofList (a ++ a) = ofList a
  apply Quotient.sound
  intro x
  simp [mem_append]

theorem join_bot (q : Free A) : join bottom q = q := by
  refine Quotient.inductionOn q ?_
  intro a
  rfl

def freeJoinBot (A : Type u) : JoinBot (Free A) where
  join := join
  bot := bottom
  assoc := join_assoc
  comm := join_comm
  idem := join_idem
  leftId := join_bot

def eval (J : JoinBot B) (f : A → B) : List A → B
  | [] => J.bot
  | a :: as => (J.join (f a) (eval J f as))

theorem eval_append (J : JoinBot B) (f : A → B) (l r : List A) :
    eval J f (l ++ r) = J.join (eval J f l) (eval J f r) := by
  induction l with
  | nil => exact (J.leftId _).symm
  | cons a l ih =>
    change J.join (f a) (eval J f (l ++ r)) =
      J.join (J.join (f a) (eval J f l)) (eval J f r)
    rw [ih, J.assoc]

theorem absorb (J : JoinBot B) (f : A → B) (a : A) (l : List A) (h : mem a l) :
    J.join (f a) (eval J f l) = eval J f l := by
  induction l with
  | nil => exact False.elim h
  | cons b l ih =>
    change a = b ∨ mem a l at h
    rcases h with hab | hin
    · subst b
      change J.join (f a) (J.join (f a) (eval J f l)) = J.join (f a) (eval J f l)
      rw [← J.assoc, J.idem]
    · change J.join (f a) (J.join (f b) (eval J f l)) = J.join (f b) (eval J f l)
      rw [← J.assoc, J.comm (f a) (f b), J.assoc, ih hin]

theorem subset_eval (J : JoinBot B) (f : A → B) (l r : List A)
    (h : ∀ a, mem a l → mem a r) :
    J.join (eval J f l) (eval J f r) = eval J f r := by
  induction l with
  | nil => exact J.leftId _
  | cons a l ih =>
    have ha : mem a r := h a (Or.inl rfl)
    have ht : ∀ b, mem b l → mem b r := fun b hb => h b (Or.inr hb)
    change J.join (J.join (f a) (eval J f l)) (eval J f r) = eval J f r
    rw [J.assoc, ih ht]
    exact absorb J f a r ha

theorem eval_respects (J : JoinBot B) (f : A → B) {l r : List A}
    (h : same l r) : eval J f l = eval J f r := by
  calc
    eval J f l = J.join (eval J f r) (eval J f l) :=
      (subset_eval J f r l (fun a ha => (h a).mpr ha)).symm
    _ = J.join (eval J f l) (eval J f r) := J.comm _ _
    _ = eval J f r := subset_eval J f l r (fun a ha => (h a).mp ha)

def extend (J : JoinBot B) (f : A → B) (q : Free A) : B :=
  Quotient.liftOn q (eval J f) (by intro l r h; exact eval_respects J f h)

theorem extend_gen (J : JoinBot B) (f : A → B) (a : A) :
    extend J f (gen a) = f a := by
  change J.join (f a) J.bot = f a
  rw [J.comm, J.leftId]

theorem extend_bot (J : JoinBot B) (f : A → B) :
    extend J f bottom = J.bot := rfl

theorem extend_join (J : JoinBot B) (f : A → B) (q r : Free A) :
    extend J f (join q r) = J.join (extend J f q) (extend J f r) := by
  refine Quotient.inductionOn q ?_
  intro l
  refine Quotient.inductionOn r ?_
  intro s
  change eval J f (l ++ s) = J.join (eval J f l) (eval J f s)
  exact eval_append J f l s

def Extends (J : JoinBot B) (f : A → B) (h : Free A → B) : Prop :=
  h bottom = J.bot ∧ (∀ a, h (gen a) = f a) ∧
  (∀ q r, h (join q r) = J.join (h q) (h r))

theorem unique (J : JoinBot B) (f : A → B) (h : Free A → B)
    (hh : Extends J f h) : h = extend J f := by
  funext q
  refine Quotient.inductionOn q ?_
  intro l
  induction l with
  | nil => exact hh.1
  | cons a l ih =>
    change h (join (gen a) (ofList l)) = J.join (f a) (extend J f (ofList l))
    change h (ofList l) = extend J f (ofList l) at ih
    rw [hh.2.2, hh.2.1, ih]

theorem universal (J : JoinBot B) (f : A → B) :
    ∃ h : Free A → B, Extends J f h ∧ ∀ g, Extends J f g → g = h := by
  exact ⟨extend J f, ⟨extend_bot J f, extend_gen J f, extend_join J f⟩, unique J f⟩

theorem left_projection_not_comm : ¬ ∀ q r : Free Bool, q = r := by
  intro h
  have he : ofList [false] = ofList [true] := h _ _
  have hm : same [false] [true] := Quotient.exact he
  have hno : ¬ mem false [true] := by simp [mem]
  exact hno ((hm false).mp (Or.inl rfl))

#print axioms freeJoinBot
#print axioms universal

end FreeObjectPilot
