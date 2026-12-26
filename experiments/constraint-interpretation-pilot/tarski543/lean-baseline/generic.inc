theorem generic_left {A : Type u} (add : A → A → A) (z : A)
    (comm : ∀ x y, add x y = add y x) (right : ∀ x, add x z = x)
    (x : A) : add z x = x :=
  (comm z x).trans (right x)
#print axioms generic_left

theorem generic_right {A : Type u} (add : A → A → A) (z : A)
    (comm : ∀ x y, add x y = add y x) (left : ∀ x, add z x = x)
    (x : A) : add x z = x :=
  (comm x z).trans (left x)
#print axioms generic_right

theorem generic_left_inverse {A : Type u} (add : A → A → A) (z : A) (neg : A → A)
    (comm : ∀ x y, add x y = add y x)
    (right : ∀ x, add x (neg x) = z) (x : A) : add (neg x) x = z :=
  (comm (neg x) x).trans (right x)
#print axioms generic_left_inverse

theorem generic_right_inverse {A : Type u} (add : A → A → A) (z : A) (neg : A → A)
    (comm : ∀ x y, add x y = add y x)
    (left : ∀ x, add (neg x) x = z) (x : A) : add x (neg x) = z :=
  (comm x (neg x)).trans (left x)
#print axioms generic_right_inverse

theorem generic_zero {A : Type u} (op : A → A → A)
    (z : A → A) (neg : A → A → A) (add : A → A → A → A)
    (rec : ∀ a x y, op x y = add a x (neg a y))
    (inv : ∀ a x, add a x (neg a x) = z a)
    (a b : A) : z a = z b :=
  ((inv a a).symm.trans (rec a a a).symm).trans ((rec b a a).trans (inv b a))
#print axioms generic_zero

theorem generic_neg {A : Type u} (op : A → A → A)
    (z : A → A) (neg : A → A → A) (add : A → A → A → A)
    (rec : ∀ a x y, op x y = add a x (neg a y))
    (zi : ∀ a b, z a = z b)
    (left : ∀ a x, add a (z a) x = x)
    (a b x : A) : neg a x = neg b x := by
  calc
    neg a x = add a (z a) (neg a x) := (left a (neg a x)).symm
    _ = op (z a) x := (rec a (z a) x).symm
    _ = op (z b) x := congrArg (fun q => op q x) (zi a b)
    _ = add b (z b) (neg b x) := rec b (z b) x
    _ = neg b x := left b (neg b x)
#print axioms generic_neg

theorem generic_double_neg {A : Type u} (add : A → A → A) (z : A) (neg : A → A)
    (left : ∀ x, add z x = x) (right : ∀ x, add x z = x)
    (inv : ∀ x, add (neg x) x = z)
    (assoc : ∀ x y w, add (add x y) w = add x (add y w))
    (x : A) : neg (neg x) = x := by
  calc
    neg (neg x) = add (neg (neg x)) z := (right (neg (neg x))).symm
    _ = add (neg (neg x)) (add (neg x) x) :=
      congrArg (add (neg (neg x))) (inv x).symm
    _ = add (add (neg (neg x)) (neg x)) x := (assoc (neg (neg x)) (neg x) x).symm
    _ = add z x := congrArg (fun t => add t x) (inv (neg x))
    _ = x := left x
#print axioms generic_double_neg

theorem generic_add {A : Type u} (op : A → A → A)
    (z : A → A) (neg : A → A → A) (add : A → A → A → A)
    (rec : ∀ a x y, op x y = add a x (neg a y))
    (ni : ∀ a b x, neg a x = neg b x)
    (left : ∀ a x, add a (z a) x = x)
    (right : ∀ a x, add a x (z a) = x)
    (inv : ∀ a x, add a (neg a x) x = z a)
    (assoc : ∀ a x y w, add a (add a x y) w = add a x (add a y w))
    (a b x y : A) : add a x y = add b x y := by
  have ha := generic_double_neg (add a) (z a) (neg a) (left a) (right a) (inv a) (assoc a) y
  have hb := generic_double_neg (add b) (z b) (neg b) (left b) (right b) (inv b) (assoc b) y
  calc
    add a x y = add a x (neg a (neg a y)) := congrArg (add a x) ha.symm
    _ = op x (neg a y) := (rec a x (neg a y)).symm
    _ = op x (neg b y) := congrArg (op x) (ni a b y)
    _ = add b x (neg b (neg b y)) := rec b x (neg b y)
    _ = add b x y := congrArg (add b x) hb
#print axioms generic_add
