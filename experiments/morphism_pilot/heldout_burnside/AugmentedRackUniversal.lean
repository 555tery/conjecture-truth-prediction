import Mathlib.Algebra.Quandle
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Tactic.Group

namespace AugmentedRack

variable {G T : Type*} [Group G] [MulAction G T]

def rackOf (p : T → G) (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹) : Rack T where
  act x y := p x • y
  invAct x y := (p x)⁻¹ • y
  left_inv x y := inv_smul_smul (p x) y
  right_inv x y := smul_inv_smul (p x) y
  self_distrib := by
    intro x y z
    change p x • (p y • z) = p (p x • y) • (p x • z)
    rw [hp (p x) y]
    calc
      p x • (p y • z) = (p x * p y) • z := (mul_smul (p x) (p y) z).symm
      _ = ((p x * p y * (p x)⁻¹) * p x) • z :=
        congrArg (fun g : G => g • z) (by group)
      _ = (p x * p y * (p x)⁻¹) • (p x • z) := mul_smul _ _ _

theorem freeAt (coord : T → G)
    (hc : ∀ (g : G) (z : T), coord (g • z) = g * coord z) (z : T) :
    Function.Injective (fun g : G => g • z) := by
  intro g h hgh
  have he := congrArg coord hgh
  rw [hc g z, hc h z] at he
  exact mul_right_cancel he

def faithfulOfCoord [Nonempty T] (coord : T → G)
    (hc : ∀ (g : G) (z : T), coord (g • z) = g * coord z) : FaithfulSMul G T where
  eq_of_smul_eq_smul h := freeAt coord hc (Classical.choice (inferInstance : Nonempty T)) (h _)

def translation (p : T → G) (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (x : T) : Equiv.Perm T :=
  @Rack.act' T (rackOf p hp) x

theorem translation_eq (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹) (x : T) :
    translation p hp x = MulAction.toPermHom G T (p x) :=
  Equiv.ext (fun _ => rfl)

theorem translation_pow (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (x : T) (n : ℕ) (hn : p x ^ n = 1) :
    translation p hp x ^ n = 1 := by
  rw [translation_eq p hp x, ← map_pow, hn, map_one]

theorem closure_eq_range (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (hgen : Subgroup.closure (Set.range p) = ⊤) :
    Subgroup.closure (Set.range (translation p hp)) = (MulAction.toPermHom G T).range := by
  have hrange : Set.range (translation p hp) =
      (MulAction.toPermHom G T) '' Set.range p := by
    ext σ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨p x, ⟨x, rfl⟩, (translation_eq p hp x).symm⟩
    · rintro ⟨g, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, translation_eq p hp x⟩
  rw [hrange, ← MonoidHom.map_closure, hgen]
  ext σ
  constructor
  · rintro ⟨g, _, h⟩
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    exact ⟨g, by simp, h⟩

noncomputable def innerIso [FaithfulSMul G T] (p : T → G)
    (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (hgen : Subgroup.closure (Set.range p) = ⊤) :
    G ≃* ↥(Subgroup.closure (Set.range (translation p hp))) := by
  rw [closure_eq_range p hp hgen]
  exact Equiv.Perm.subgroupOfMulAction G T

end AugmentedRack

#print axioms AugmentedRack.rackOf
#print axioms AugmentedRack.freeAt
#print axioms AugmentedRack.faithfulOfCoord
#print axioms AugmentedRack.translation_eq
#print axioms AugmentedRack.translation_pow
#print axioms AugmentedRack.closure_eq_range
#print axioms AugmentedRack.innerIso

namespace AugmentedRack

section Generation

variable {G T I : Type*} [Group G]

theorem rangeClosureFromSeeds (p : T → G) (seed : I → T) (mark : I → G)
    (hseed : ∀ i, p (seed i) = mark i)
    (hgen : Subgroup.closure (Set.range mark) = ⊤) :
    Subgroup.closure (Set.range p) = ⊤ := by
  apply top_unique
  rw [← hgen]
  apply Subgroup.closure_mono
  rintro g ⟨i, rfl⟩
  exact ⟨seed i, hseed i⟩

end Generation

section Coordinate

variable {G X : Type*} [Group G]

def coordinateAction (G X : Type*) [Group G] : MulAction G (X × G) where
  smul g z := (z.1, g * z.2)
  one_smul := by
    rintro ⟨i, a⟩
    change (i, 1 * a) = (i, a)
    rw [one_mul]
  mul_smul := by
    rintro g h ⟨i, a⟩
    change (i, (g * h) * a) = (i, g * (h * a))
    rw [mul_assoc]

def CoordinateMarkerLaw (p : X × G → G) : Prop :=
  ∀ (g : G) (z : X × G), p (z.1, g * z.2) = g * p z * g⁻¹

theorem coordinateMarker_at (p : X × G → G) (hp : CoordinateMarkerLaw p)
    (i : X) (g : G) : p (i, g) = g * p (i, 1) * g⁻¹ := by
  simpa only [mul_one] using hp g (i, 1)

theorem coordinateMarker_unique (p q : X × G → G)
    (hp : CoordinateMarkerLaw p) (hq : CoordinateMarkerLaw q)
    (hseed : ∀ i, p (i, 1) = q (i, 1)) : p = q := by
  funext z
  rcases z with ⟨i, g⟩
  rw [coordinateMarker_at p hp i g, coordinateMarker_at q hq i g, hseed i]

def coordinateRackOf (p : X × G → G) (hp : CoordinateMarkerLaw p) : Rack (X × G) := by
  letI : MulAction G (X × G) := coordinateAction G X
  exact rackOf p hp

noncomputable def coordinateInnerIso [Nonempty X] (p : X × G → G)
    (hp : CoordinateMarkerLaw p) (mark : X → G)
    (hseed : ∀ i, p (i, 1) = mark i)
    (hgen : Subgroup.closure (Set.range mark) = ⊤) :
    G ≃* ↥(Subgroup.closure (Set.range (@Rack.act' (X × G) (coordinateRackOf p hp)))) := by
  letI : MulAction G (X × G) := coordinateAction G X
  letI : FaithfulSMul G (X × G) :=
    faithfulOfCoord (fun z : X × G => z.2) (fun _ _ => rfl)
  have hgenp := rangeClosureFromSeeds p (fun i : X => (i, (1 : G))) mark hseed hgen
  exact innerIso p hp hgenp

theorem coordinateTranslationPow (p : X × G → G)
    (hp : CoordinateMarkerLaw p) (n : ℕ) (hn : ∀ g : G, g ^ n = 1)
    (z : X × G) :
    (@Rack.act' (X × G) (coordinateRackOf p hp) z) ^ n = 1 := by
  letI : MulAction G (X × G) := coordinateAction G X
  exact translation_pow p hp z n (hn (p z))

end Coordinate

section Lift

variable {G H X T : Type*} [Group G] [Group H] [MulAction H T]

def coordinateLift (φ : G →* H) (seed : X → T) (z : X × G) : T :=
  φ z.2 • seed z.1

theorem coordinateLift_seed (φ : G →* H) (seed : X → T) (i : X) :
    coordinateLift φ seed (i, 1) = seed i := by
  change φ 1 • seed i = seed i
  rw [map_one, one_smul]

theorem coordinateLift_equiv (φ : G →* H) (seed : X → T) (g : G) (z : X × G) :
    coordinateLift φ seed (z.1, g * z.2) = φ g • coordinateLift φ seed z := by
  change φ (g * z.2) • seed z.1 = φ g • (φ z.2 • seed z.1)
  rw [map_mul, mul_smul]

theorem coordinateLift_unique (φ : G →* H) (seed : X → T) (f : X × G → T)
    (hseed : ∀ i, f (i, 1) = seed i)
    (heq : ∀ (g : G) (z : X × G), f (z.1, g * z.2) = φ g • f z) :
    f = coordinateLift φ seed := by
  funext z
  rcases z with ⟨i, g⟩
  change f (i, g) = φ g • seed i
  have h := heq g (i, 1)
  change f (i, g * 1) = φ g • f (i, 1) at h
  rw [mul_one, hseed i] at h
  exact h

theorem coordinateLift_marker (φ : G →* H) (seed : X → T)
    (p : X × G → G) (hp : CoordinateMarkerLaw p)
    (q : T → H) (hq : ∀ (h : H) (z : T), q (h • z) = h * q z * h⁻¹)
    (hseed : ∀ i, q (seed i) = φ (p (i, 1))) (z : X × G) :
    q (coordinateLift φ seed z) = φ (p z) := by
  rcases z with ⟨i, g⟩
  change q (φ g • seed i) = φ (p (i, g))
  rw [hq, hseed i, coordinateMarker_at p hp i g]
  simp only [map_mul, map_inv]

theorem coordinateLift_rack (φ : G →* H) (seed : X → T)
    (p : X × G → G) (hp : CoordinateMarkerLaw p)
    (q : T → H) (hq : ∀ (h : H) (z : T), q (h • z) = h * q z * h⁻¹)
    (hseed : ∀ i, q (seed i) = φ (p (i, 1))) (x y : X × G) :
    coordinateLift φ seed (y.1, p x * y.2) =
      q (coordinateLift φ seed x) • coordinateLift φ seed y := by
  rw [coordinateLift_equiv, coordinateLift_marker φ seed p hp q hq hseed x]

end Lift

section YangBaxter

variable {G T : Type*} [Group G] [MulAction G T]

def switchEquiv (p : T → G) : Equiv.Perm (T × T) where
  toFun z := (p z.1 • z.2, z.1)
  invFun z := (z.2, (p z.2)⁻¹ • z.1)
  left_inv := by
    rintro ⟨x, y⟩
    change (x, (p x)⁻¹ • (p x • y)) = (x, y)
    rw [inv_smul_smul]
  right_inv := by
    rintro ⟨y, x⟩
    change (p x • ((p x)⁻¹ • y), x) = (y, x)
    rw [smul_inv_smul]

def R12 (p : T → G) (z : T × T × T) : T × T × T :=
  (p z.1 • z.2.1, z.1, z.2.2)

def R23 (p : T → G) (z : T × T × T) : T × T × T :=
  (z.1, p z.2.1 • z.2.2, z.2.1)

theorem braid (p : T → G) (hp : ∀ (g : G) (z : T), p (g • z) = g * p z * g⁻¹)
    (x y z : T) :
    R12 p (R23 p (R12 p (x, y, z))) = R23 p (R12 p (R23 p (x, y, z))) := by
  change (p (p x • y) • (p x • z), p x • y, x) =
    (p x • (p y • z), p x • y, x)
  have h : p x • (p y • z) = p (p x • y) • (p x • z) :=
    @Shelf.self_distrib T (rackOf p hp).toShelf x y z
  rw [h]

end YangBaxter

end AugmentedRack

#print axioms AugmentedRack.rangeClosureFromSeeds
#print axioms AugmentedRack.coordinateAction
#print axioms AugmentedRack.coordinateMarker_unique
#print axioms AugmentedRack.coordinateRackOf
#print axioms AugmentedRack.coordinateInnerIso
#print axioms AugmentedRack.coordinateTranslationPow
#print axioms AugmentedRack.coordinateLift_unique
#print axioms AugmentedRack.coordinateLift_marker
#print axioms AugmentedRack.coordinateLift_rack
#print axioms AugmentedRack.switchEquiv
#print axioms AugmentedRack.braid

namespace AugmentedRack

section BraceBarrier

variable {G T : Type*} [Group G] [MulAction G T]

theorem marker_trivial_of_swap (p : T → G) (coord : T → G)
    (hc : ∀ (g : G) (z : T), coord (g • z) = g * coord z)
    (e : T) (hswap : ∀ x : T, switchEquiv p (x, e) = (e, x)) :
    ∀ x, p x = 1 := by
  intro x
  apply freeAt coord hc e
  have he : p x • e = e := congrArg Prod.fst (hswap x)
  simpa only [one_smul] using he

theorem swap_of_involutive (p : T → G)
    (hinv : Function.Involutive (switchEquiv p)) (e : T) :
    ∀ x : T, switchEquiv p (x, e) = (e, x) := by
  intro x
  have he := congrArg Prod.snd (hinv (x, e))
  change p x • e = e at he
  change (p x • e, x) = (e, x)
  rw [he]

theorem group_trivial_of_markers (p : T → G) (hm : ∀ x, p x = 1)
    (hgen : Subgroup.closure (Set.range p) = ⊤) : Subsingleton G := by
  have hb : Subgroup.closure (Set.range p) ≤ (⊥ : Subgroup G) := by
    apply (Subgroup.closure_le _).2
    rintro g ⟨x, rfl⟩
    rw [hm x]
    exact (⊥ : Subgroup G).one_mem
  rw [hgen] at hb
  refine ⟨?_⟩
  intro a b
  have ha : a ∈ (⊥ : Subgroup G) := hb (by simp)
  have hb' : b ∈ (⊥ : Subgroup G) := hb (by simp)
  have ha' : a = 1 := by simpa using ha
  have hb'' : b = 1 := by simpa using hb'
  exact ha'.trans hb''.symm

theorem group_trivial_of_swap (p : T → G) (coord : T → G)
    (hc : ∀ (g : G) (z : T), coord (g • z) = g * coord z)
    (hgen : Subgroup.closure (Set.range p) = ⊤)
    (e : T) (hswap : ∀ x : T, switchEquiv p (x, e) = (e, x)) : Subsingleton G :=
  group_trivial_of_markers p (marker_trivial_of_swap p coord hc e hswap) hgen

end BraceBarrier

end AugmentedRack

#print axioms AugmentedRack.marker_trivial_of_swap
#print axioms AugmentedRack.swap_of_involutive
#print axioms AugmentedRack.group_trivial_of_markers
#print axioms AugmentedRack.group_trivial_of_swap

namespace AugmentedRack

section RackHomUniqueness

variable {G H X T : Type*} [Group G] [Group H] [MulAction H T]

theorem rackHom_equivariant_of_generating_seeds (φ : G →* H) (p : X × G → G)
    (q : T → H) (mark : X → G) (seed : X → T) (F : X × G → T)
    (hmark : ∀ i, p (i, 1) = mark i)
    (hseed : ∀ i, F (i, 1) = seed i)
    (hφ : ∀ i, φ (mark i) = q (seed i))
    (hgen : Subgroup.closure (Set.range mark) = ⊤)
    (hhom : ∀ (x y : X × G), F (y.1, p x * y.2) = q (F x) • F y) :
    ∀ (g : G) (z : X × G), F (z.1, g * z.2) = φ g • F z := by
  let K : Subgroup G := {
    carrier := {g | ∀ z : X × G, F (z.1, g * z.2) = φ g • F z}
    one_mem' := by
      rintro ⟨i, a⟩
      change F (i, 1 * a) = φ 1 • F (i, a)
      rw [one_mul, map_one, one_smul]
    mul_mem' := by
      intro g h hg hh z
      change F (z.1, (g * h) * z.2) = φ (g * h) • F z
      calc
        F (z.1, (g * h) * z.2) = F (z.1, g * (h * z.2)) := by rw [mul_assoc]
        _ = φ g • F (z.1, h * z.2) := hg (z.1, h * z.2)
        _ = φ g • (φ h • F z) := congrArg (fun t : T => φ g • t) (hh z)
        _ = φ (g * h) • F z := by rw [map_mul, mul_smul]
    inv_mem' := by
      intro g hg z
      have h := hg (z.1, g⁻¹ * z.2)
      change F (z.1, g * (g⁻¹ * z.2)) = φ g • F (z.1, g⁻¹ * z.2) at h
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h
      have hinv := congrArg (fun t : T => (φ g)⁻¹ • t) h
      rw [inv_smul_smul] at hinv
      change (φ g)⁻¹ • F z = F (z.1, g⁻¹ * z.2) at hinv
      change F (z.1, g⁻¹ * z.2) = φ (g⁻¹) • F z
      rw [map_inv]
      exact hinv.symm
  }
  have hK : Subgroup.closure (Set.range mark) ≤ K := by
    apply (Subgroup.closure_le K).2
    rintro g ⟨i, rfl⟩
    change ∀ z : X × G, F (z.1, mark i * z.2) = φ (mark i) • F z
    intro z
    have h := hhom (i, 1) z
    rw [hmark i, hseed i, ← hφ i] at h
    exact h
  rw [hgen] at hK
  intro g z
  have hg : g ∈ K := hK (by simp)
  have he : ∀ z : X × G, F (z.1, g * z.2) = φ g • F z := hg
  exact he z

theorem coordinateLift_unique_rackHom (φ : G →* H) (p : X × G → G)
    (q : T → H) (mark : X → G) (seed : X → T) (F : X × G → T)
    (hmark : ∀ i, p (i, 1) = mark i)
    (hseed : ∀ i, F (i, 1) = seed i)
    (hφ : ∀ i, φ (mark i) = q (seed i))
    (hgen : Subgroup.closure (Set.range mark) = ⊤)
    (hhom : ∀ (x y : X × G), F (y.1, p x * y.2) = q (F x) • F y) :
    F = coordinateLift φ seed :=
  coordinateLift_unique φ seed F hseed
    (rackHom_equivariant_of_generating_seeds φ p q mark seed F hmark hseed hφ hgen hhom)

end RackHomUniqueness

end AugmentedRack

#print axioms AugmentedRack.rackHom_equivariant_of_generating_seeds
#print axioms AugmentedRack.coordinateLift_unique_rackHom
