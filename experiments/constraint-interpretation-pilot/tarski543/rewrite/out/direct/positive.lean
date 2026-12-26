set_option autoImplicit false

universe u

theorem rule_0 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op v0 (op v1 (op v2 (op v0 v1)))) = v2 := (h v2 v0 v1).symm

#print axioms rule_0

theorem rule_1 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op v0 (op (op v1 (op v2 v0)) v1)) = v2 := by
  calc
    (op v0 (op (op v1 (op v2 v0)) v1)) = (op v0 (op (op v1 (op v2 v0)) (op v2 (op v0 (op v1 (op v2 v0)))))) := congrArg (fun hole => (op v0 (op (op v1 (op v2 v0)) hole))) ((rule_0 op h v2 v0 v1).symm)
    (op v0 (op (op v1 (op v2 v0)) (op v2 (op v0 (op v1 (op v2 v0)))))) = v2 := (rule_0 op h v0 (op v1 (op v2 v0)) v2)

theorem rule_2 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op (op v0 (op v1 v2)) (op v0 v1)) = v2 := by
  calc
    (op (op v0 (op v1 v2)) (op v0 v1)) = (op (op v0 (op v1 v2)) (op (op v1 (op v2 (op v0 (op v1 v2)))) v1)) := congrArg (fun hole => (op (op v0 (op v1 v2)) (op hole v1))) ((rule_0 op h v1 v2 v0).symm)
    (op (op v0 (op v1 v2)) (op (op v1 (op v2 (op v0 (op v1 v2)))) v1)) = v2 := (rule_1 op h (op v0 (op v1 v2)) v1 v2)

theorem rule_3 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op (op v0 v1) (op v2 v1)) = (op v0 v2) := by
  calc
    (op (op v0 v1) (op v2 v1)) = (op v0 (op v1 (op (op (op v0 v1) (op v2 v1)) (op v0 v1)))) := (rule_0 op h v0 v1 (op (op v0 v1) (op v2 v1))).symm
    (op v0 (op v1 (op (op (op v0 v1) (op v2 v1)) (op v0 v1)))) = (op v0 v2) := congrArg (fun hole => (op v0 hole)) ((rule_1 op h v1 (op v0 v1) v2))

theorem rule_4 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op v0 (op v1 (op v2 v0))) = (op v2 v1) := by
  calc
    (op v0 (op v1 (op v2 v0))) = (op v0 (op v1 (op (op v2 v1) (op v0 v1)))) := congrArg (fun hole => (op v0 (op v1 hole))) ((rule_3 op h v2 v1 v0).symm)
    (op v0 (op v1 (op (op v2 v1) (op v0 v1)))) = (op v2 v1) := (rule_0 op h v0 v1 (op v2 v1))

theorem rule_5 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op v0 (op v0 v1)) = v1 := by
  calc
    (op v0 (op v0 v1)) = (op v0 (op v2 (op v1 (op v0 v2)))) := congrArg (fun hole => (op v0 hole)) ((rule_4 op h v2 v1 v0).symm)
    (op v0 (op v2 (op v1 (op v0 v2)))) = v1 := (rule_0 op h v0 v2 v1)

theorem rule_6 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op v0 (op v1 v1)) = v0 := by
  calc
    (op v0 (op v1 v1)) = (op v1 (op v1 (op v0 (op v1 v1)))) := (rule_5 op h v1 (op v0 (op v1 v1)) v2).symm
    (op v1 (op v1 (op v0 (op v1 v1)))) = v0 := (rule_0 op h v1 v1 v0)

theorem rule_7 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op v0 v0) = (op v1 v1) := by
  calc
    (op v0 v0) = (op v1 (op v0 (op v0 v1))) := (rule_4 op h v1 v0 v0).symm
    (op v1 (op v0 (op v0 v1))) = (op v1 v1) := congrArg (fun hole => (op v1 hole)) ((rule_5 op h v0 v1 v2))

theorem rule_8 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op (op v0 (op v1 v2)) v0) = (op v2 v1) := by
  calc
    (op (op v0 (op v1 v2)) v0) = (op (op v0 (op v1 v2)) (op v1 (op v2 (op v0 (op v1 v2))))) := congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) ((rule_0 op h v1 v2 v0).symm)
    (op (op v0 (op v1 v2)) (op v1 (op v2 (op v0 (op v1 v2))))) = (op v2 v1) := (rule_4 op h (op v0 (op v1 v2)) v1 v2)

theorem rule_9 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op (op v0 (op v1 v2)) v2) = (op v0 v1) := by
  calc
    (op (op v0 (op v1 v2)) v2) = (op v0 (op v2 (op (op v0 (op v1 v2)) v0))) := (rule_4 op h v0 v2 (op v0 (op v1 v2))).symm
    (op v0 (op v2 (op (op v0 (op v1 v2)) v0))) = (op v0 v1) := congrArg (fun hole => (op v0 hole)) ((rule_1 op h v2 v0 v1))

theorem rule_10 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op v0 (op v1 v2)) = (op v2 (op v1 v0)) := by
  calc
    (op v0 (op v1 v2)) = (op v2 (op (op v1 v2) (op v0 v2))) := (rule_4 op h v2 (op v1 v2) v0).symm
    (op v2 (op (op v1 v2) (op v0 v2))) = (op v2 (op v1 v0)) := congrArg (fun hole => (op v2 hole)) ((rule_3 op h v1 v2 v0))

theorem rule_11 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op (op v0 v1) (op v0 v2)) = (op v2 v1) := by
  calc
    (op (op v0 v1) (op v0 v2)) = (op (op v0 v1) (op v1 (op v2 (op v0 v1)))) := congrArg (fun hole => (op (op v0 v1) hole)) ((rule_4 op h v1 v2 v0).symm)
    (op (op v0 v1) (op v1 (op v2 (op v0 v1)))) = (op v2 v1) := (rule_4 op h (op v0 v1) v1 v2)

theorem rule_12 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 v1) (op (op v2 v1) v2)) = v0 := by
  calc
    (op (op v0 v1) (op (op v2 v1) v2)) = (op v2 (op (op v2 v1) (op v0 v1))) := (rule_10 op h v2 (op v2 v1) (op v0 v1)).symm
    (op v2 (op (op v2 v1) (op v0 v1))) = (op v2 (op (op v2 v1) (op v0 (op v2 (op v2 v1))))) := congrArg (fun hole => (op v2 (op (op v2 v1) (op v0 hole)))) ((rule_5 op h v2 v1 v3).symm)
    (op v2 (op (op v2 v1) (op v0 (op v2 (op v2 v1))))) = v0 := (rule_0 op h v2 (op v2 v1) v0)

theorem rule_13 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 (op (op v1 v2) v1)) v2) = v0 := by
  calc
    (op (op v0 (op (op v1 v2) v1)) v2) = (op (op v1 (op (op v1 v2) v0)) v2) := congrArg (fun hole => (op hole v2)) ((rule_10 op h v1 (op v1 v2) v0).symm)
    (op (op v1 (op (op v1 v2) v0)) v2) = (op (op v1 (op (op v1 v2) v0)) (op v1 (op v1 v2))) := congrArg (fun hole => (op (op v1 (op (op v1 v2) v0)) hole)) ((rule_5 op h v1 v2 v3).symm)
    (op (op v1 (op (op v1 v2) v0)) (op v1 (op v1 v2))) = v0 := (rule_2 op h v1 (op v1 v2) v0)

theorem rule_14 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 v0) (op (op v1 v2) v1)) = v2 := by
  calc
    (op (op v0 v0) (op (op v1 v2) v1)) = (op (op v0 v0) (op (op v1 (op v2 (op v0 v0))) v1)) := congrArg (fun hole => (op (op v0 v0) (op (op v1 hole) v1))) ((rule_6 op h v2 v0 v3).symm)
    (op (op v0 v0) (op (op v1 (op v2 (op v0 v0))) v1)) = v2 := (rule_1 op h (op v0 v0) v1 v2)

theorem rule_15 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 v0) (op v1 v2)) = (op v2 v1) := by
  calc
    (op (op v0 v0) (op v1 v2)) = (op v2 (op v1 (op v0 v0))) := (rule_10 op h v2 v1 (op v0 v0)).symm
    (op v2 (op v1 (op v0 v0))) = (op (op v2 (op v0 v0)) (op v1 (op v0 v0))) := congrArg (fun hole => (op hole (op v1 (op v0 v0)))) ((rule_6 op h v2 v0 v3).symm)
    (op (op v2 (op v0 v0)) (op v1 (op v0 v0))) = (op v2 v1) := (rule_3 op h v2 (op v0 v0) v1)

theorem rule_16 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 : A) : (op (op v0 v1) v2) = (op (op v0 v2) v1) := by
  calc
    (op (op v0 v1) v2) = (op (op v1 (op v2 (op v0 v1))) v1) := (rule_8 op h v1 v2 (op v0 v1)).symm
    (op (op v1 (op v2 (op v0 v1))) v1) = (op (op v0 v2) v1) := congrArg (fun hole => (op hole v1)) ((rule_4 op h v1 v2 v0))

theorem rule_17 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 v0) v1) = (op (op v2 v2) v1) := by
  calc
    (op (op v0 v0) v1) = (op (op v0 v1) v0) := (rule_16 op h v0 v1 v0).symm
    (op (op v0 v1) v0) = (op (op v2 (op v0 (op v0 v1))) v2) := (rule_8 op h v2 v0 (op v0 v1)).symm
    (op (op v2 (op v0 (op v0 v1))) v2) = (op (op v2 v1) v2) := congrArg (fun hole => (op (op v2 hole) v2)) ((rule_5 op h v0 v1 v3))
    (op (op v2 v1) v2) = (op (op v2 v2) v1) := (rule_16 op h v2 v1 v2)

theorem rule_20 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 v1) v0) = (op (op v2 v1) v2) := by
  calc
    (op (op v0 v1) v0) = (op (op v0 v0) v1) := (rule_16 op h v0 v0 v1).symm
    (op (op v0 v0) v1) = (op (op v2 v1) (op v2 (op v0 v0))) := (rule_11 op h v2 v1 (op v0 v0)).symm
    (op (op v2 v1) (op v2 (op v0 v0))) = (op (op v2 v1) v2) := congrArg (fun hole => (op (op v2 v1) hole)) ((rule_6 op h v2 v0 v3))

theorem rule_21 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 (op (op v0 v1) v2)) v1) = v2 := by
  calc
    (op (op v0 (op (op v0 v1) v2)) v1) = (op (op v2 (op (op v0 v1) v0)) v1) := congrArg (fun hole => (op hole v1)) ((rule_10 op h v0 (op v0 v1) v2))
    (op (op v2 (op (op v0 v1) v0)) v1) = v2 := (rule_13 op h v2 v0 v1 v3)

theorem rule_22 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op (op v0 (op (op v0 v1) v2)) (op v2 v3)) v1) = v3 := by
  calc
    (op (op (op v0 (op (op v0 v1) v2)) (op v2 v3)) v1) = (op (op (op v0 (op (op v0 v2) v1)) (op v2 v3)) v1) := congrArg (fun hole => (op (op (op v0 hole) (op v2 v3)) v1)) ((rule_16 op h v0 v2 v1).symm)
    (op (op (op v0 (op (op v0 v2) v1)) (op v2 v3)) v1) = (op (op (op v1 (op (op v0 v2) v0)) (op v2 v3)) v1) := congrArg (fun hole => (op (op hole (op v2 v3)) v1)) ((rule_10 op h v1 (op v0 v2) v0).symm)
    (op (op (op v1 (op (op v0 v2) v0)) (op v2 v3)) v1) = (op (op v3 (op v2 (op v1 (op (op v0 v2) v0)))) v1) := congrArg (fun hole => (op hole v1)) ((rule_10 op h v3 v2 (op v1 (op (op v0 v2) v0))).symm)
    (op (op v3 (op v2 (op v1 (op (op v0 v2) v0)))) v1) = (op (op v3 v1) (op v2 (op v1 (op (op v0 v2) v0)))) := (rule_16 op h v3 v1 (op v2 (op v1 (op (op v0 v2) v0)))).symm
    (op (op v3 v1) (op v2 (op v1 (op (op v0 v2) v0)))) = (op (op v1 (op (op v0 v2) v0)) (op v2 (op v3 v1))) := (rule_10 op h (op v1 (op (op v0 v2) v0)) v2 (op v3 v1)).symm
    (op (op v1 (op (op v0 v2) v0)) (op v2 (op v3 v1))) = (op (op v1 (op v2 (op v3 v1))) (op (op v0 v2) v0)) := (rule_16 op h v1 (op v2 (op v3 v1)) (op (op v0 v2) v0)).symm
    (op (op v1 (op v2 (op v3 v1))) (op (op v0 v2) v0)) = (op (op v1 (op v2 (op v3 v1))) (op (op v0 (op v3 (op v1 (op v2 (op v3 v1))))) v0)) := congrArg (fun hole => (op (op v1 (op v2 (op v3 v1))) (op (op v0 hole) v0))) ((rule_0 op h v3 v1 v2).symm)
    (op (op v1 (op v2 (op v3 v1))) (op (op v0 (op v3 (op v1 (op v2 (op v3 v1))))) v0)) = v3 := (rule_1 op h (op v1 (op v2 (op v3 v1))) v0 v3)

theorem rule_23 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 (op (op v0 v1) v2)) v3) = (op v1 (op v3 v2)) := by
  calc
    (op (op v0 (op (op v0 v1) v2)) v3) = (op (op v0 (op (op v0 v2) v1)) v3) := congrArg (fun hole => (op (op v0 hole) v3)) ((rule_16 op h v0 v2 v1).symm)
    (op (op v0 (op (op v0 v2) v1)) v3) = (op (op v1 (op (op v0 v2) v0)) v3) := congrArg (fun hole => (op hole v3)) ((rule_10 op h v1 (op v0 v2) v0).symm)
    (op (op v1 (op (op v0 v2) v0)) v3) = (op (op v1 v3) (op (op v0 v2) v0)) := (rule_16 op h v1 v3 (op (op v0 v2) v0)).symm
    (op (op v1 v3) (op (op v0 v2) v0)) = (op (op v1 v3) (op (op v0 (op (op v1 (op v3 v2)) (op v1 v3))) v0)) := congrArg (fun hole => (op (op v1 v3) (op (op v0 hole) v0))) ((rule_2 op h v1 v3 v2).symm)
    (op (op v1 v3) (op (op v0 (op (op v1 (op v3 v2)) (op v1 v3))) v0)) = (op v1 (op v3 v2)) := (rule_1 op h (op v1 v3) v0 (op v1 (op v3 v2)))

theorem rule_25 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 (op v1 v2)) v3) = (op (op v0 (op v3 v2)) v1) := by
  calc
    (op (op v0 (op v1 v2)) v3) = (op (op (op v0 (op v1 v2)) (op v0 v1)) (op v3 (op v0 v1))) := (rule_3 op h (op v0 (op v1 v2)) (op v0 v1) v3).symm
    (op (op (op v0 (op v1 v2)) (op v0 v1)) (op v3 (op v0 v1))) = (op v2 (op v3 (op v0 v1))) := congrArg (fun hole => (op hole (op v3 (op v0 v1)))) ((rule_2 op h v0 v1 v2))
    (op v2 (op v3 (op v0 v1))) = (op (op v0 v1) (op v3 v2)) := (rule_10 op h v2 v3 (op v0 v1))
    (op (op v0 v1) (op v3 v2)) = (op (op v0 (op v3 v2)) v1) := (rule_16 op h v0 v1 (op v3 v2))

theorem rule_27 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 (op (op v1 v2) v1)) v3) = (op v0 (op v3 v2)) := by
  calc
    (op (op v0 (op (op v1 v2) v1)) v3) = (op (op v0 (op v3 v1)) (op v1 v2)) := (rule_25 op h v0 v3 v1 (op v1 v2)).symm
    (op (op v0 (op v3 v1)) (op v1 v2)) = (op (op v0 (op v1 v2)) (op v3 v1)) := (rule_16 op h v0 (op v1 v2) (op v3 v1)).symm
    (op (op v0 (op v1 v2)) (op v3 v1)) = (op (op v0 (op v1 v2)) (op (op v3 v2) (op v1 v2))) := congrArg (fun hole => (op (op v0 (op v1 v2)) hole)) ((rule_3 op h v3 v2 v1).symm)
    (op (op v0 (op v1 v2)) (op (op v3 v2) (op v1 v2))) = (op v0 (op v3 v2)) := (rule_3 op h v0 (op v1 v2) (op v3 v2))

theorem rule_28 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op v0 (op (op v0 (op v1 v2)) v3)) = (op v1 (op v2 v3)) := by
  calc
    (op v0 (op (op v0 (op v1 v2)) v3)) = (op v0 (op (op v0 (op v3 v2)) v1)) := congrArg (fun hole => (op v0 hole)) ((rule_25 op h v0 v3 v2 v1).symm)
    (op v0 (op (op v0 (op v3 v2)) v1)) = (op v1 (op (op v0 (op v3 v2)) v0)) := (rule_10 op h v1 (op v0 (op v3 v2)) v0).symm
    (op v1 (op (op v0 (op v3 v2)) v0)) = (op v1 (op (op v0 (op (op v1 (op v2 v3)) v1)) v0)) := congrArg (fun hole => (op v1 (op (op v0 hole) v0))) ((rule_8 op h v1 v2 v3).symm)
    (op v1 (op (op v0 (op (op v1 (op v2 v3)) v1)) v0)) = (op v1 (op v2 v3)) := (rule_1 op h v1 v0 (op v1 (op v2 v3)))

theorem rule_29 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op (op v0 (op (op v1 v2) v3)) v2) = (op v0 (op v1 v3)) := by
  calc
    (op (op v0 (op (op v1 v2) v3)) v2) = (op (op v3 (op (op v1 v2) v0)) v2) := congrArg (fun hole => (op hole v2)) ((rule_10 op h v3 (op v1 v2) v0).symm)
    (op (op v3 (op (op v1 v2) v0)) v2) = (op (op v3 (op v2 v0)) (op v1 v2)) := (rule_25 op h v3 v2 v0 (op v1 v2)).symm
    (op (op v3 (op v2 v0)) (op v1 v2)) = (op v2 (op v1 (op v3 (op v2 v0)))) := (rule_10 op h v2 v1 (op v3 (op v2 v0))).symm
    (op v2 (op v1 (op v3 (op v2 v0)))) = (op v0 (op (op v1 (op v3 (op v2 v0))) (op v2 v0))) := (rule_4 op h v0 (op v1 (op v3 (op v2 v0))) v2).symm
    (op v0 (op (op v1 (op v3 (op v2 v0))) (op v2 v0))) = (op v0 (op v1 v3)) := congrArg (fun hole => (op v0 hole)) ((rule_9 op h v1 v3 (op v2 v0)))

theorem rule_30 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 v4 : A) : (op v0 (op (op v1 v2) v1)) = (op v0 (op (op v3 v3) v2)) := by
  calc
    (op v0 (op (op v1 v2) v1)) = (op (op (op v3 v2) (op (op v1 v2) v1)) (op (op v3 v2) v0)) := (rule_11 op h (op v3 v2) (op (op v1 v2) v1) v0).symm
    (op (op (op v3 v2) (op (op v1 v2) v1)) (op (op v3 v2) v0)) = (op v3 (op (op v3 v2) v0)) := congrArg (fun hole => (op hole (op (op v3 v2) v0))) ((rule_12 op h v3 v2 v1 v4))
    (op v3 (op (op v3 v2) v0)) = (op v0 (op (op v3 v2) v3)) := (rule_10 op h v3 (op v3 v2) v0)
    (op v0 (op (op v3 v2) v3)) = (op v0 (op (op v3 v3) v2)) := congrArg (fun hole => (op v0 hole)) ((rule_16 op h v3 v2 v3))

theorem rule_32 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 v4 : A) : (op v0 (op (op v1 v1) v2)) = (op v3 (op (op v3 v0) v2)) := by
  calc
    (op v0 (op (op v1 v1) v2)) = (op v0 (op (op v1 v2) v1)) := congrArg (fun hole => (op v0 hole)) ((rule_16 op h v1 v2 v1).symm)
    (op v0 (op (op v1 v2) v1)) = (op v2 (op (op v3 (op (op v0 (op (op v1 v2) v1)) v2)) v3)) := (rule_1 op h v2 v3 (op v0 (op (op v1 v2) v1))).symm
    (op v2 (op (op v3 (op (op v0 (op (op v1 v2) v1)) v2)) v3)) = (op v2 (op (op v3 v0) v3)) := congrArg (fun hole => (op v2 (op (op v3 hole) v3))) ((rule_13 op h v0 v1 v2 v4))
    (op v2 (op (op v3 v0) v3)) = (op v3 (op (op v3 v0) v2)) := (rule_10 op h v2 (op v3 v0) v3)

theorem rule_33 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 v4 : A) : (op v0 (op (op v1 v1) v2)) = (op v0 (op (op v3 v3) v2)) := by
  calc
    (op v0 (op (op v1 v1) v2)) = (op v0 (op (op v1 v2) v1)) := congrArg (fun hole => (op v0 hole)) ((rule_16 op h v1 v2 v1).symm)
    (op v0 (op (op v1 v2) v1)) = (op (op (op v3 v3) (op (op v1 v2) v1)) (op (op v3 v3) v0)) := (rule_11 op h (op v3 v3) (op (op v1 v2) v1) v0).symm
    (op (op (op v3 v3) (op (op v1 v2) v1)) (op (op v3 v3) v0)) = (op v2 (op (op v3 v3) v0)) := congrArg (fun hole => (op hole (op (op v3 v3) v0))) ((rule_14 op h v3 v1 v2 v4))
    (op v2 (op (op v3 v3) v0)) = (op v0 (op (op v3 v3) v2)) := (rule_10 op h v2 (op v3 v3) v0)

theorem rule_35 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 v4 : A) : (op (op v0 (op (op v1 v1) v2)) v3) = (op v0 (op v3 v2)) := by
  calc
    (op (op v0 (op (op v1 v1) v2)) v3) = (op (op v2 (op (op v1 v1) v0)) v3) := congrArg (fun hole => (op hole v3)) ((rule_10 op h v2 (op v1 v1) v0).symm)
    (op (op v2 (op (op v1 v1) v0)) v3) = (op (op v2 v3) (op (op v1 v1) v0)) := (rule_16 op h v2 v3 (op (op v1 v1) v0)).symm
    (op (op v2 v3) (op (op v1 v1) v0)) = (op v0 (op (op v1 v1) (op v2 v3))) := (rule_10 op h v0 (op v1 v1) (op v2 v3)).symm
    (op v0 (op (op v1 v1) (op v2 v3))) = (op v0 (op v3 v2)) := congrArg (fun hole => (op v0 hole)) ((rule_15 op h v1 v2 v3 v4))

theorem rule_37 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 v4 : A) : (op v0 (op (op v0 v1) v2)) = (op v3 (op (op v3 v1) v2)) := by
  calc
    (op v0 (op (op v0 v1) v2)) = (op v1 (op (op v3 (op (op v0 (op (op v0 v1) v2)) v1)) v3)) := (rule_1 op h v1 v3 (op v0 (op (op v0 v1) v2))).symm
    (op v1 (op (op v3 (op (op v0 (op (op v0 v1) v2)) v1)) v3)) = (op v1 (op (op v3 v2) v3)) := congrArg (fun hole => (op v1 (op (op v3 hole) v3))) ((rule_21 op h v0 v1 v2 v4))
    (op v1 (op (op v3 v2) v3)) = (op v3 (op (op v3 v2) v1)) := (rule_10 op h v1 (op v3 v2) v3)
    (op v3 (op (op v3 v2) v1)) = (op v3 (op (op v3 v1) v2)) := congrArg (fun hole => (op v3 hole)) ((rule_16 op h v3 v2 v1))

theorem rule_38 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 v4 : A) : (op v0 (op (op v1 v2) v1)) = (op v3 (op (op v3 v0) v2)) := by
  calc
    (op v0 (op (op v1 v2) v1)) = (op v0 (op (op v1 v1) v2)) := congrArg (fun hole => (op v0 hole)) ((rule_16 op h v1 v1 v2).symm)
    (op v0 (op (op v1 v1) v2)) = (op (op v3 (op (op v3 v0) v2)) (op v1 v1)) := (rule_23 op h v3 v0 v2 (op v1 v1)).symm
    (op (op v3 (op (op v3 v0) v2)) (op v1 v1)) = (op v3 (op (op v3 v0) v2)) := (rule_6 op h (op v3 (op (op v3 v0) v2)) v1 v4)

theorem rule_39 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 : A) : (op v0 (op (op v1 v2) v3)) = (op v2 (op (op v1 v0) v3)) := by
  calc
    (op v0 (op (op v1 v2) v3)) = (op v0 (op (op v1 v3) v2)) := congrArg (fun hole => (op v0 hole)) ((rule_16 op h v1 v3 v2).symm)
    (op v0 (op (op v1 v3) v2)) = (op (op v1 (op (op v1 v0) v2)) (op v1 v3)) := (rule_23 op h v1 v0 v2 (op v1 v3)).symm
    (op (op v1 (op (op v1 v0) v2)) (op v1 v3)) = (op v3 (op (op v1 v0) v2)) := (rule_11 op h v1 (op (op v1 v0) v2) v3)
    (op v3 (op (op v1 v0) v2)) = (op v2 (op (op v1 v0) v3)) := (rule_10 op h v3 (op v1 v0) v2)

theorem rule_49 {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (v0 v1 v2 v3 v4 : A) : (op (op v0 (op (op v1 v2) v3)) v4) = (op (op v0 (op (op v4 v2) v3)) v1) := by
  calc
    (op (op v0 (op (op v1 v2) v3)) v4) = (op (op v0 (op (op v1 v3) v2)) v4) := congrArg (fun hole => (op (op v0 hole) v4)) ((rule_16 op h v1 v3 v2).symm)
    (op (op v0 (op (op v1 v3) v2)) v4) = (op (op v2 (op (op v1 v3) v0)) v4) := congrArg (fun hole => (op hole v4)) ((rule_10 op h v2 (op v1 v3) v0).symm)
    (op (op v2 (op (op v1 v3) v0)) v4) = (op (op v2 (op v4 v0)) (op v1 v3)) := (rule_25 op h v2 v4 v0 (op v1 v3)).symm
    (op (op v2 (op v4 v0)) (op v1 v3)) = (op (op v2 (op v1 v3)) (op v4 v0)) := (rule_16 op h v2 (op v1 v3) (op v4 v0)).symm
    (op (op v2 (op v1 v3)) (op v4 v0)) = (op v0 (op v4 (op v2 (op v1 v3)))) := (rule_10 op h v0 v4 (op v2 (op v1 v3))).symm
    (op v0 (op v4 (op v2 (op v1 v3)))) = (op (op v2 (op v1 v3)) (op v4 v0)) := (rule_10 op h (op v2 (op v1 v3)) v4 v0).symm
    (op (op v2 (op v1 v3)) (op v4 v0)) = (op (op v2 (op (op v4 v0) v3)) v1) := (rule_25 op h v2 v1 v3 (op v4 v0))
    (op (op v2 (op (op v4 v0) v3)) v1) = (op (op v0 (op (op v4 v2) v3)) v1) := congrArg (fun hole => (op hole v1)) ((rule_39 op h v2 v4 v0 v3))

theorem candidate_0_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_0_zero_independent

theorem candidate_0_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_0_neg_independent

theorem candidate_0_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y b : A) : (op a (op (op a x) y)) = (op b (op (op b x) y)) := by
  calc
    (op a (op (op a x) y)) = (op b (op (op b x) y)) := (rule_37 op h a x y b (op a (op (op a x) y)))

#print axioms candidate_0_add_independent

theorem candidate_0_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y : A) : (op a (op (op a x) y)) = (op a (op (op a y) x)) := by
  calc
    (op a (op (op a x) y)) = (op a (op (op a y) x)) := congrArg (fun hole => (op a hole)) ((rule_16 op h a y x).symm)

#print axioms candidate_0_addition_commutative

theorem candidate_0_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y z : A) : (op a (op (op a (op a (op (op a x) y))) z)) = (op a (op (op a x) (op a (op (op a y) z)))) := by
  calc
    (op a (op (op a (op a (op (op a x) y))) z)) = (op a (op (op (op a x) y) z)) := (rule_28 op h a a (op (op a x) y) z)
    (op a (op (op (op a x) y) z)) = (op a (op (op (op a y) x) z)) := congrArg (fun hole => (op a (op hole z))) ((rule_16 op h a y x).symm)
    (op a (op (op (op a y) x) z)) = (op a (op (op (op a y) z) x)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a y) z x).symm)
    (op a (op (op (op a y) z) x)) = (op x (op (op (op a y) z) a)) := (rule_10 op h x (op (op a y) z) a).symm
    (op x (op (op (op a y) z) a)) = (op (op a (op (op a x) a)) (op (op a y) z)) := (rule_23 op h a x a (op (op a y) z)).symm
    (op (op a (op (op a x) a)) (op (op a y) z)) = (op (op a (op (op a y) z)) (op (op a x) a)) := (rule_16 op h a (op (op a y) z) (op (op a x) a)).symm
    (op (op a (op (op a y) z)) (op (op a x) a)) = (op a (op (op a x) (op a (op (op a y) z)))) := (rule_10 op h a (op a x) (op a (op (op a y) z))).symm

#print axioms candidate_0_addition_associative

theorem candidate_0_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op a a)) x)) = x := by
  calc
    (op a (op (op a (op a a)) x)) = (op a (op a x)) := (rule_28 op h a a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_0_left_identity

theorem candidate_0_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op a a))) = x := by
  calc
    (op a (op (op a x) (op a a))) = (op a (op a x)) := (rule_4 op h a (op a x) a)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_0_right_identity

theorem candidate_0_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op (op a a) x)) x)) = (op a a) := by
  calc
    (op a (op (op a (op (op a a) x)) x)) = (op (op a a) (op x x)) := (rule_28 op h a (op a a) x x)
    (op (op a a) (op x x)) = (op a a) := (rule_6 op h (op a a) x (op (op a a) (op x x)))

#print axioms candidate_0_left_inverse

theorem candidate_0_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op (op a a) x))) = (op a a) := by
  calc
    (op a (op (op a x) (op (op a a) x))) = (op (op (op a a) x) (op (op a x) a)) := (rule_10 op h a (op a x) (op (op a a) x))
    (op (op (op a a) x) (op (op a x) a)) = (op a a) := (rule_12 op h (op a a) x a (op (op (op a a) x) (op (op a x) a)))

#print axioms candidate_0_right_inverse

theorem candidate_0_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y : A) : (op a (op (op a x) (op (op a a) y))) = (op x y) := by
  calc
    (op a (op (op a x) (op (op a a) y))) = (op (op (op a a) y) (op (op a x) a)) := (rule_10 op h a (op a x) (op (op a a) y))
    (op (op (op a a) y) (op (op a x) a)) = (op (op (op a a) (op (op a x) a)) y) := (rule_16 op h (op a a) y (op (op a x) a))
    (op (op (op a a) (op (op a x) a)) y) = (op (op a a) (op y x)) := (rule_27 op h (op a a) a x y)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_0_recover_source

theorem candidate_1_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_1_zero_independent

theorem candidate_1_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_1_neg_independent

theorem candidate_1_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x b : A) : (op a (op (op a y) x)) = (op b (op (op b y) x)) := by
  calc
    (op a (op (op a y) x)) = (op b (op (op b y) x)) := (rule_37 op h a y x b (op a (op (op a y) x)))

#print axioms candidate_1_add_independent

theorem candidate_1_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op a (op (op a y) x)) = (op a (op (op a x) y)) := by
  calc
    (op a (op (op a y) x)) = (op a (op (op a x) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h a y x))

#print axioms candidate_1_addition_commutative

theorem candidate_1_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a z y x : A) : (op a (op (op a z) (op a (op (op a y) x)))) = (op a (op (op a (op a (op (op a z) y))) x)) := by
  calc
    (op a (op (op a z) (op a (op (op a y) x)))) = (op (op a (op (op a y) x)) (op (op a z) a)) := (rule_10 op h a (op a z) (op a (op (op a y) x)))
    (op (op a (op (op a y) x)) (op (op a z) a)) = (op y (op (op (op a z) a) x)) := (rule_23 op h a y x (op (op a z) a))
    (op y (op (op (op a z) a) x)) = (op x (op (op (op a z) a) y)) := (rule_10 op h y (op (op a z) a) x)
    (op x (op (op (op a z) a) y)) = (op a (op (op (op a z) x) y)) := (rule_39 op h x (op a z) a y)
    (op a (op (op (op a z) x) y)) = (op a (op (op (op a x) z) y)) := congrArg (fun hole => (op a (op hole y))) ((rule_16 op h a z x))
    (op a (op (op (op a x) z) y)) = (op a (op (op (op a x) y) z)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a x) z y))
    (op a (op (op (op a x) y) z)) = (op a (op (op (op a x) z) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a x) z y).symm)
    (op a (op (op (op a x) z) y)) = (op a (op (op (op a z) x) y)) := congrArg (fun hole => (op a (op hole y))) ((rule_16 op h a z x).symm)
    (op a (op (op (op a z) x) y)) = (op a (op (op (op a z) y) x)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a z) y x).symm)
    (op a (op (op (op a z) y) x)) = (op a (op (op a (op a (op (op a z) y))) x)) := (rule_28 op h a a (op (op a z) y) x).symm

#print axioms candidate_1_addition_associative

theorem candidate_1_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op a a))) = x := by
  calc
    (op a (op (op a x) (op a a))) = (op a (op a x)) := (rule_4 op h a (op a x) a)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_1_left_identity

theorem candidate_1_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op a a)) x)) = x := by
  calc
    (op a (op (op a (op a a)) x)) = (op a (op a x)) := (rule_28 op h a a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_1_right_identity

theorem candidate_1_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op (op a a) x))) = (op a a) := by
  calc
    (op a (op (op a x) (op (op a a) x))) = (op (op (op a a) x) (op (op a x) a)) := (rule_10 op h a (op a x) (op (op a a) x))
    (op (op (op a a) x) (op (op a x) a)) = (op a a) := (rule_12 op h (op a a) x a (op (op (op a a) x) (op (op a x) a)))

#print axioms candidate_1_left_inverse

theorem candidate_1_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op (op a a) x)) x)) = (op a a) := by
  calc
    (op a (op (op a (op (op a a) x)) x)) = (op (op a a) (op x x)) := (rule_28 op h a (op a a) x x)
    (op (op a a) (op x x)) = (op a a) := (rule_6 op h (op a a) x (op (op a a) (op x x)))

#print axioms candidate_1_right_inverse

theorem candidate_1_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op a (op (op a (op (op a a) y)) x)) = (op x y) := by
  calc
    (op a (op (op a (op (op a a) y)) x)) = (op (op a a) (op y x)) := (rule_28 op h a (op a a) y x)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_1_recover_source

theorem candidate_2_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_2_zero_independent

theorem candidate_2_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_2_neg_independent

theorem candidate_2_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y b : A) : (op x (op (op a a) y)) = (op x (op (op b b) y)) := by
  calc
    (op x (op (op a a) y)) = (op x (op (op b b) y)) := (rule_33 op h x a y b (op x (op (op a a) y)))

#print axioms candidate_2_add_independent

theorem candidate_2_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a a) y)) = (op y (op (op a a) x)) := by
  calc
    (op x (op (op a a) y)) = (op y (op (op a a) x)) := (rule_10 op h x (op a a) y)

#print axioms candidate_2_addition_commutative

theorem candidate_2_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y z : A) : (op (op x (op (op a a) y)) (op (op a a) z)) = (op x (op (op a a) (op y (op (op a a) z)))) := by
  calc
    (op (op x (op (op a a) y)) (op (op a a) z)) = (op (op x (op (op (op a a) z) y)) (op a a)) := (rule_25 op h x (op a a) y (op (op a a) z))
    (op (op x (op (op (op a a) z) y)) (op a a)) = (op x (op (op (op a a) z) y)) := (rule_6 op h (op x (op (op (op a a) z) y)) a (op (op x (op (op (op a a) z) y)) (op a a)))
    (op x (op (op (op a a) z) y)) = (op x (op (op (op a a) y) z)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op a a) z y))
    (op x (op (op (op a a) y) z)) = (op x (op (op (op a a) z) y)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op a a) z y).symm)
    (op x (op (op (op a a) z) y)) = (op y (op (op (op a a) z) x)) := (rule_10 op h y (op (op a a) z) x).symm
    (op y (op (op (op a a) z) x)) = (op (op y (op (op (op a a) z) x)) (op a a)) := (rule_6 op h (op y (op (op (op a a) z) x)) a (op (op y (op (op (op a a) z) x)) (op a a))).symm
    (op (op y (op (op (op a a) z) x)) (op a a)) = (op (op y (op (op a a) x)) (op (op a a) z)) := (rule_25 op h y (op a a) x (op (op a a) z)).symm
    (op (op y (op (op a a) x)) (op (op a a) z)) = (op (op y (op (op a a) z)) (op (op a a) x)) := (rule_16 op h y (op (op a a) z) (op (op a a) x)).symm
    (op (op y (op (op a a) z)) (op (op a a) x)) = (op x (op (op a a) (op y (op (op a a) z)))) := (rule_10 op h x (op a a) (op y (op (op a a) z))).symm

#print axioms candidate_2_addition_associative

theorem candidate_2_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op a a) x)) = x := by
  calc
    (op (op a a) (op (op a a) x)) = x := (rule_5 op h (op a a) x (op (op a a) (op (op a a) x)))

#print axioms candidate_2_left_identity

theorem candidate_2_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op a a))) = x := by
  calc
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_2_right_identity

theorem candidate_2_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op a a) x)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op a a) x)) = (op a a) := (rule_7 op h (op (op a a) x) a (op (op (op a a) x) (op (op a a) x)))

#print axioms candidate_2_left_inverse

theorem candidate_2_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op (op a a) x))) = (op a a) := by
  calc
    (op x (op (op a a) (op (op a a) x))) = (op (op a a) (op a a)) := (rule_4 op h x (op a a) (op a a))
    (op (op a a) (op a a)) = (op a a) := (rule_3 op h a a a)

#print axioms candidate_2_right_inverse

theorem candidate_2_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a a) (op (op a a) y))) = (op x y) := by
  calc
    (op x (op (op a a) (op (op a a) y))) = (op (op (op a a) y) (op (op a a) x)) := (rule_10 op h x (op a a) (op (op a a) y))
    (op (op (op a a) y) (op (op a a) x)) = (op x y) := (rule_11 op h (op a a) y x)

#print axioms candidate_2_recover_source

theorem candidate_3_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_3_zero_independent

theorem candidate_3_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_3_neg_independent

theorem candidate_3_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y b : A) : (op x (op (op a y) a)) = (op x (op (op b y) b)) := by
  calc
    (op x (op (op a y) a)) = (op a (op (op a y) x)) := (rule_10 op h x (op a y) a)
    (op a (op (op a y) x)) = (op a (op (op a x) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h a y x))
    (op a (op (op a x) y)) = (op b (op (op b x) y)) := (rule_37 op h a x y b (op a (op (op a x) y)))
    (op b (op (op b x) y)) = (op b (op (op b y) x)) := congrArg (fun hole => (op b hole)) ((rule_16 op h b y x).symm)
    (op b (op (op b y) x)) = (op x (op (op b y) b)) := (rule_10 op h x (op b y) b).symm

#print axioms candidate_3_add_independent

theorem candidate_3_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a y) a)) = (op y (op (op a x) a)) := by
  calc
    (op x (op (op a y) a)) = (op y (op (op a x) a)) := (rule_39 op h x a y a)

#print axioms candidate_3_addition_commutative

theorem candidate_3_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y z : A) : (op (op x (op (op a y) a)) (op (op a z) a)) = (op x (op (op a (op y (op (op a z) a))) a)) := by
  calc
    (op (op x (op (op a y) a)) (op (op a z) a)) = (op (op x (op (op (op a z) a) a)) (op a y)) := (rule_25 op h x (op a y) a (op (op a z) a))
    (op (op x (op (op (op a z) a) a)) (op a y)) = (op (op x (op (op (op a y) a) a)) (op a z)) := (rule_49 op h x (op a z) a a (op a y))
    (op (op x (op (op (op a y) a) a)) (op a z)) = (op (op a (op (op (op a y) a) x)) (op a z)) := congrArg (fun hole => (op hole (op a z))) ((rule_10 op h x (op (op a y) a) a))
    (op (op a (op (op (op a y) a) x)) (op a z)) = (op z (op (op (op a y) a) x)) := (rule_11 op h a (op (op (op a y) a) x) z)
    (op z (op (op (op a y) a) x)) = (op x (op (op (op a y) a) z)) := (rule_10 op h z (op (op a y) a) x)
    (op x (op (op (op a y) a) z)) = (op a (op (op (op a y) x) z)) := (rule_39 op h x (op a y) a z)
    (op a (op (op (op a y) x) z)) = (op a (op (op (op a x) y) z)) := congrArg (fun hole => (op a (op hole z))) ((rule_16 op h a y x))
    (op a (op (op (op a x) y) z)) = (op a (op (op (op a x) z) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a x) z y).symm)
    (op a (op (op (op a x) z) y)) = (op a (op (op (op a z) x) y)) := congrArg (fun hole => (op a (op hole y))) ((rule_16 op h a z x).symm)
    (op a (op (op (op a z) x) y)) = (op x (op (op (op a z) a) y)) := (rule_39 op h x (op a z) a y).symm
    (op x (op (op (op a z) a) y)) = (op y (op (op (op a z) a) x)) := (rule_10 op h y (op (op a z) a) x).symm
    (op y (op (op (op a z) a) x)) = (op a (op (op a (op y (op (op a z) a))) x)) := (rule_28 op h a y (op (op a z) a) x).symm
    (op a (op (op a (op y (op (op a z) a))) x)) = (op x (op (op a (op y (op (op a z) a))) a)) := (rule_10 op h x (op a (op y (op (op a z) a))) a).symm

#print axioms candidate_3_addition_associative

theorem candidate_3_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op a x) a)) = x := by
  calc
    (op (op a a) (op (op a x) a)) = x := (rule_14 op h a a x (op (op a a) (op (op a x) a)))

#print axioms candidate_3_left_identity

theorem candidate_3_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a (op a a)) a)) = x := by
  calc
    (op x (op (op a (op a a)) a)) = (op a (op (op a (op a a)) x)) := (rule_10 op h x (op a (op a a)) a)
    (op a (op (op a (op a a)) x)) = (op a (op a x)) := (rule_28 op h a a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_3_right_identity

theorem candidate_3_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op a x) a)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op a x) a)) = (op a a) := (rule_12 op h (op a a) x a (op (op (op a a) x) (op (op a x) a)))

#print axioms candidate_3_left_inverse

theorem candidate_3_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a (op (op a a) x)) a)) = (op a a) := by
  calc
    (op x (op (op a (op (op a a) x)) a)) = (op a a) := (rule_1 op h x a (op a a))

#print axioms candidate_3_right_inverse

theorem candidate_3_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a (op (op a a) y)) a)) = (op x y) := by
  calc
    (op x (op (op a (op (op a a) y)) a)) = (op a (op (op a (op (op a a) y)) x)) := (rule_10 op h x (op a (op (op a a) y)) a)
    (op a (op (op a (op (op a a) y)) x)) = (op (op a a) (op y x)) := (rule_28 op h a (op a a) y x)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_3_recover_source

theorem candidate_4_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_4_zero_independent

theorem candidate_4_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_4_neg_independent

theorem candidate_4_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x x) y)) = (op x (op (op x x) y)) := by
  calc
    (op x (op (op x x) y)) = (op x (op (op x x) y)) := (rule_32 op h x x y x (op x (op (op x x) y)))

#print axioms candidate_4_add_independent

theorem candidate_4_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x x) y)) = (op y (op (op y y) x)) := by
  calc
    (op x (op (op x x) y)) = (op x (op (op y y) y)) := (rule_30 op h x y y x (op x (op (op x x) y))).symm
    (op x (op (op y y) y)) = (op y (op (op y y) x)) := (rule_10 op h y (op y y) x).symm

#print axioms candidate_4_addition_commutative

theorem candidate_4_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op (op a a) (op a a)) x)) = x := by
  calc
    (op (op a a) (op (op (op a a) (op a a)) x)) = (op x (op (op a a) (op a a))) := (rule_15 op h a (op (op a a) (op a a)) x (op (op a a) (op (op (op a a) (op a a)) x)))
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_4_left_identity

theorem candidate_4_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x x) (op a a))) = x := by
  calc
    (op x (op (op x x) (op a a))) = (op (op a a) (op (op x x) x)) := (rule_10 op h x (op x x) (op a a))
    (op (op a a) (op (op x x) x)) = x := (rule_14 op h a x x (op (op a a) (op (op x x) x)))

#print axioms candidate_4_right_identity

theorem candidate_4_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op (op (op a a) x) (op (op a a) x)) x)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op (op (op a a) x) (op (op a a) x)) x)) = (op (op a a) (op (op (op a a) x) (op (op a a) x))) := (rule_3 op h (op a a) x (op (op (op a a) x) (op (op a a) x)))
    (op (op a a) (op (op (op a a) x) (op (op a a) x))) = (op a a) := (rule_6 op h (op a a) (op (op a a) x) (op (op a a) (op (op (op a a) x) (op (op a a) x))))

#print axioms candidate_4_left_inverse

theorem candidate_4_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x x) (op (op a a) x))) = (op a a) := by
  calc
    (op x (op (op x x) (op (op a a) x))) = (op (op a a) (op x x)) := (rule_4 op h x (op x x) (op a a))
    (op (op a a) (op x x)) = (op a a) := (rule_6 op h (op a a) x (op (op a a) (op x x)))

#print axioms candidate_4_right_inverse

theorem candidate_4_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op x x) (op (op a a) y))) = (op x y) := by
  calc
    (op x (op (op x x) (op (op a a) y))) = (op (op (op a a) y) (op (op x x) x)) := (rule_10 op h x (op x x) (op (op a a) y))
    (op (op (op a a) y) (op (op x x) x)) = (op (op (op a a) (op (op x x) x)) y) := (rule_16 op h (op a a) y (op (op x x) x))
    (op (op (op a a) (op (op x x) x)) y) = (op (op a a) (op y x)) := (rule_27 op h (op a a) x x y)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_4_recover_source

theorem candidate_5_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_5_zero_independent

theorem candidate_5_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_5_neg_independent

theorem candidate_5_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x y) x)) = (op x (op (op x y) x)) := by
  calc
    (op x (op (op x y) x)) = (op x (op (op x y) x)) := (rule_10 op h x (op x y) x)

#print axioms candidate_5_add_independent

theorem candidate_5_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x y) x)) = (op y (op (op y x) y)) := by
  calc
    (op x (op (op x y) x)) = (op y (op (op y x) y)) := (rule_38 op h x x y y (op x (op (op x y) x)))

#print axioms candidate_5_addition_commutative

theorem candidate_5_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op (op a a) x) (op a a))) = x := by
  calc
    (op (op a a) (op (op (op a a) x) (op a a))) = x := (rule_14 op h a (op a a) x (op (op a a) (op (op (op a a) x) (op a a))))

#print axioms candidate_5_left_identity

theorem candidate_5_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x (op a a)) x)) = x := by
  calc
    (op x (op (op x (op a a)) x)) = (op a (op a x)) := (rule_28 op h x a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_5_right_identity

theorem candidate_5_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op (op (op a a) x) x) (op (op a a) x))) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op (op (op a a) x) x) (op (op a a) x))) = (op a a) := (rule_12 op h (op a a) x (op (op a a) x) (op (op (op a a) x) (op (op (op (op a a) x) x) (op (op a a) x))))

#print axioms candidate_5_left_inverse

theorem candidate_5_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x (op (op a a) x)) x)) = (op a a) := by
  calc
    (op x (op (op x (op (op a a) x)) x)) = (op a a) := (rule_1 op h x x (op a a))

#print axioms candidate_5_right_inverse

theorem candidate_5_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op x (op (op a a) y)) x)) = (op x y) := by
  calc
    (op x (op (op x (op (op a a) y)) x)) = (op (op a a) (op y x)) := (rule_28 op h x (op a a) y x)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_5_recover_source

theorem candidate_6_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_6_zero_independent

theorem candidate_6_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_6_neg_independent

theorem candidate_6_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op y y) y)) = (op x (op (op y y) y)) := by
  calc
    (op x (op (op y y) y)) = (op x (op (op y y) y)) := (rule_30 op h x y y y (op x (op (op y y) y)))

#print axioms candidate_6_add_independent

theorem candidate_6_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op y y) y)) = (op y (op (op x x) x)) := by
  calc
    (op x (op (op y y) y)) = (op x (op (op x x) y)) := (rule_30 op h x y y x (op x (op (op y y) y)))
    (op x (op (op x x) y)) = (op y (op (op x x) x)) := (rule_10 op h y (op x x) x).symm

#print axioms candidate_6_addition_commutative

theorem candidate_6_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y z : A) : (op (op x (op (op y y) y)) (op (op z z) z)) = (op x (op (op (op y (op (op z z) z)) (op y (op (op z z) z))) (op y (op (op z z) z)))) := by
  calc
    (op (op x (op (op y y) y)) (op (op z z) z)) = (op (op x (op (op (op z z) z) y)) (op y y)) := (rule_25 op h x (op y y) y (op (op z z) z))
    (op (op x (op (op (op z z) z) y)) (op y y)) = (op x (op (op (op z z) z) y)) := (rule_6 op h (op x (op (op (op z z) z) y)) y (op (op x (op (op (op z z) z) y)) (op y y)))
    (op x (op (op (op z z) z) y)) = (op x (op (op (op z z) y) z)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op z z) z y))
    (op x (op (op (op z z) y) z)) = (op x (op (op (op z y) z) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_16 op h z z y))
    (op x (op (op (op z y) z) z)) = (op x (op (op (op z z) y) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_16 op h z z y).symm)
    (op x (op (op (op z z) y) z)) = (op x (op (op (op z z) z) y)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op z z) z y).symm)
    (op x (op (op (op z z) z) y)) = (op x (op (op (op y (op (op z z) z)) (op y (op (op z z) z))) (op y (op (op z z) z)))) := congrArg (fun hole => (op x hole)) ((rule_8 op h (op y (op (op z z) z)) y (op (op z z) z)).symm)

#print axioms candidate_6_addition_associative

theorem candidate_6_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op x x) x)) = x := by
  calc
    (op (op a a) (op (op x x) x)) = x := (rule_14 op h a x x (op (op a a) (op (op x x) x)))

#print axioms candidate_6_left_identity

theorem candidate_6_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op (op a a) (op a a)) (op a a))) = x := by
  calc
    (op x (op (op (op a a) (op a a)) (op a a))) = (op (op a a) (op (op (op a a) (op a a)) x)) := (rule_10 op h x (op (op a a) (op a a)) (op a a))
    (op (op a a) (op (op (op a a) (op a a)) x)) = (op x (op (op a a) (op a a))) := (rule_15 op h a (op (op a a) (op a a)) x (op (op a a) (op (op (op a a) (op a a)) x)))
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_6_right_identity

theorem candidate_6_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op x x) x)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op x x) x)) = (op a a) := (rule_12 op h (op a a) x x (op (op (op a a) x) (op (op x x) x)))

#print axioms candidate_6_left_inverse

theorem candidate_6_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op (op (op a a) x) (op (op a a) x)) (op (op a a) x))) = (op a a) := by
  calc
    (op x (op (op (op (op a a) x) (op (op a a) x)) (op (op a a) x))) = (op a a) := (rule_1 op h x (op (op a a) x) (op a a))

#print axioms candidate_6_right_inverse

theorem candidate_6_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op (op (op a a) y) (op (op a a) y)) (op (op a a) y))) = (op x y) := by
  calc
    (op x (op (op (op (op a a) y) (op (op a a) y)) (op (op a a) y))) = (op (op (op a a) y) (op (op (op (op a a) y) (op (op a a) y)) x)) := (rule_10 op h x (op (op (op a a) y) (op (op a a) y)) (op (op a a) y))
    (op (op (op a a) y) (op (op (op (op a a) y) (op (op a a) y)) x)) = (op (op (op a a) (op (op (op (op a a) y) (op (op a a) y)) x)) y) := (rule_16 op h (op a a) y (op (op (op (op a a) y) (op (op a a) y)) x))
    (op (op (op a a) (op (op (op (op a a) y) (op (op a a) y)) x)) y) = (op (op a a) (op y x)) := (rule_35 op h (op a a) (op (op a a) y) x y (op (op (op a a) (op (op (op (op a a) y) (op (op a a) y)) x)) y))
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_6_recover_source

theorem candidate_7_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_7_zero_independent

theorem candidate_7_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_7_neg_independent

theorem candidate_7_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y a x b : A) : (op y (op (op a a) x)) = (op y (op (op b b) x)) := by
  calc
    (op y (op (op a a) x)) = (op y (op (op b b) x)) := (rule_33 op h y a x b (op y (op (op a a) x)))

#print axioms candidate_7_add_independent

theorem candidate_7_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y a x : A) : (op y (op (op a a) x)) = (op x (op (op a a) y)) := by
  calc
    (op y (op (op a a) x)) = (op x (op (op a a) y)) := (rule_10 op h y (op a a) x)

#print axioms candidate_7_addition_commutative

theorem candidate_7_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (z a y x : A) : (op z (op (op a a) (op y (op (op a a) x)))) = (op (op z (op (op a a) y)) (op (op a a) x)) := by
  calc
    (op z (op (op a a) (op y (op (op a a) x)))) = (op (op y (op (op a a) x)) (op (op a a) z)) := (rule_10 op h z (op a a) (op y (op (op a a) x)))
    (op (op y (op (op a a) x)) (op (op a a) z)) = (op (op y (op (op (op a a) z) x)) (op a a)) := (rule_25 op h y (op a a) x (op (op a a) z))
    (op (op y (op (op (op a a) z) x)) (op a a)) = (op y (op (op (op a a) z) x)) := (rule_6 op h (op y (op (op (op a a) z) x)) a (op (op y (op (op (op a a) z) x)) (op a a)))
    (op y (op (op (op a a) z) x)) = (op x (op (op (op a a) z) y)) := (rule_10 op h y (op (op a a) z) x)
    (op x (op (op (op a a) z) y)) = (op x (op (op (op a a) y) z)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op a a) z y))
    (op x (op (op (op a a) y) z)) = (op z (op (op (op a a) y) x)) := (rule_10 op h z (op (op a a) y) x).symm
    (op z (op (op (op a a) y) x)) = (op (op z (op (op (op a a) y) x)) (op a a)) := (rule_6 op h (op z (op (op (op a a) y) x)) a (op (op z (op (op (op a a) y) x)) (op a a))).symm
    (op (op z (op (op (op a a) y) x)) (op a a)) = (op (op z (op (op a a) x)) (op (op a a) y)) := (rule_25 op h z (op a a) x (op (op a a) y)).symm
    (op (op z (op (op a a) x)) (op (op a a) y)) = (op (op z (op (op a a) y)) (op (op a a) x)) := (rule_16 op h z (op (op a a) y) (op (op a a) x)).symm

#print axioms candidate_7_addition_associative

theorem candidate_7_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op a a))) = x := by
  calc
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_7_left_identity

theorem candidate_7_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op a a) x)) = x := by
  calc
    (op (op a a) (op (op a a) x)) = x := (rule_5 op h (op a a) x (op (op a a) (op (op a a) x)))

#print axioms candidate_7_right_identity

theorem candidate_7_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op (op a a) x))) = (op a a) := by
  calc
    (op x (op (op a a) (op (op a a) x))) = (op (op a a) (op a a)) := (rule_4 op h x (op a a) (op a a))
    (op (op a a) (op a a)) = (op a a) := (rule_3 op h a a a)

#print axioms candidate_7_left_inverse

theorem candidate_7_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op a a) x)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op a a) x)) = (op a a) := (rule_7 op h (op (op a a) x) a (op (op (op a a) x) (op (op a a) x)))

#print axioms candidate_7_right_inverse

theorem candidate_7_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op (op (op a a) y) (op (op a a) x)) = (op x y) := by
  calc
    (op (op (op a a) y) (op (op a a) x)) = (op x y) := (rule_11 op h (op a a) y x)

#print axioms candidate_7_recover_source

theorem candidate_8_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_8_zero_independent

theorem candidate_8_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_8_neg_independent

theorem candidate_8_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y a x b : A) : (op y (op (op a x) a)) = (op y (op (op b x) b)) := by
  calc
    (op y (op (op a x) a)) = (op a (op (op a x) y)) := (rule_10 op h y (op a x) a)
    (op a (op (op a x) y)) = (op b (op (op b x) y)) := (rule_37 op h a x y b (op a (op (op a x) y)))
    (op b (op (op b x) y)) = (op y (op (op b x) b)) := (rule_10 op h y (op b x) b).symm

#print axioms candidate_8_add_independent

theorem candidate_8_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y a x : A) : (op y (op (op a x) a)) = (op x (op (op a y) a)) := by
  calc
    (op y (op (op a x) a)) = (op x (op (op a y) a)) := (rule_39 op h y a x a)

#print axioms candidate_8_addition_commutative

theorem candidate_8_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (z a y x : A) : (op z (op (op a (op y (op (op a x) a))) a)) = (op (op z (op (op a y) a)) (op (op a x) a)) := by
  calc
    (op z (op (op a (op y (op (op a x) a))) a)) = (op a (op (op a (op y (op (op a x) a))) z)) := (rule_10 op h z (op a (op y (op (op a x) a))) a)
    (op a (op (op a (op y (op (op a x) a))) z)) = (op y (op (op (op a x) a) z)) := (rule_28 op h a y (op (op a x) a) z)
    (op y (op (op (op a x) a) z)) = (op a (op (op (op a x) y) z)) := (rule_39 op h y (op a x) a z)
    (op a (op (op (op a x) y) z)) = (op y (op (op (op a x) a) z)) := (rule_39 op h y (op a x) a z).symm
    (op y (op (op (op a x) a) z)) = (op (op a (op (op (op a x) a) z)) (op a y)) := (rule_11 op h a (op (op (op a x) a) z) y).symm
    (op (op a (op (op (op a x) a) z)) (op a y)) = (op (op z (op (op (op a x) a) a)) (op a y)) := congrArg (fun hole => (op hole (op a y))) ((rule_10 op h z (op (op a x) a) a).symm)
    (op (op z (op (op (op a x) a) a)) (op a y)) = (op (op z (op (op (op a y) a) a)) (op a x)) := (rule_49 op h z (op a y) a a (op a x)).symm
    (op (op z (op (op (op a y) a) a)) (op a x)) = (op (op z (op (op a x) a)) (op (op a y) a)) := (rule_25 op h z (op a x) a (op (op a y) a)).symm
    (op (op z (op (op a x) a)) (op (op a y) a)) = (op (op z (op (op a y) a)) (op (op a x) a)) := (rule_16 op h z (op (op a y) a) (op (op a x) a)).symm

#print axioms candidate_8_addition_associative

theorem candidate_8_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a (op a a)) a)) = x := by
  calc
    (op x (op (op a (op a a)) a)) = (op a (op (op a (op a a)) x)) := (rule_10 op h x (op a (op a a)) a)
    (op a (op (op a (op a a)) x)) = (op a (op a x)) := (rule_28 op h a a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_8_left_identity

theorem candidate_8_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op a x) a)) = x := by
  calc
    (op (op a a) (op (op a x) a)) = x := (rule_14 op h a a x (op (op a a) (op (op a x) a)))

#print axioms candidate_8_right_identity

theorem candidate_8_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a (op (op a a) x)) a)) = (op a a) := by
  calc
    (op x (op (op a (op (op a a) x)) a)) = (op a a) := (rule_1 op h x a (op a a))

#print axioms candidate_8_left_inverse

theorem candidate_8_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op a x) a)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op a x) a)) = (op a a) := (rule_12 op h (op a a) x a (op (op (op a a) x) (op (op a x) a)))

#print axioms candidate_8_right_inverse

theorem candidate_8_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op (op (op a a) y) (op (op a x) a)) = (op x y) := by
  calc
    (op (op (op a a) y) (op (op a x) a)) = (op (op (op a a) (op (op a x) a)) y) := (rule_16 op h (op a a) y (op (op a x) a))
    (op (op (op a a) (op (op a x) a)) y) = (op (op a a) (op y x)) := (rule_27 op h (op a a) a x y)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_8_recover_source

theorem candidate_9_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_9_zero_independent

theorem candidate_9_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_9_neg_independent

theorem candidate_9_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y x : A) : (op y (op (op x x) x)) = (op y (op (op x x) x)) := by
  calc
    (op y (op (op x x) x)) = (op y (op (op x x) x)) := (rule_30 op h y x x x (op y (op (op x x) x)))

#print axioms candidate_9_add_independent

theorem candidate_9_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y x : A) : (op y (op (op x x) x)) = (op x (op (op y y) y)) := by
  calc
    (op y (op (op x x) x)) = (op x (op (op x x) y)) := (rule_10 op h y (op x x) x)
    (op x (op (op x x) y)) = (op x (op (op y y) y)) := (rule_30 op h x y y x (op x (op (op x x) y))).symm

#print axioms candidate_9_addition_commutative

theorem candidate_9_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op (op a a) (op a a)) (op a a))) = x := by
  calc
    (op x (op (op (op a a) (op a a)) (op a a))) = (op (op a a) (op (op (op a a) (op a a)) x)) := (rule_10 op h x (op (op a a) (op a a)) (op a a))
    (op (op a a) (op (op (op a a) (op a a)) x)) = (op x (op (op a a) (op a a))) := (rule_15 op h a (op (op a a) (op a a)) x (op (op a a) (op (op (op a a) (op a a)) x)))
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_9_left_identity

theorem candidate_9_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op x x) x)) = x := by
  calc
    (op (op a a) (op (op x x) x)) = x := (rule_14 op h a x x (op (op a a) (op (op x x) x)))

#print axioms candidate_9_right_identity

theorem candidate_9_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op (op (op a a) x) (op (op a a) x)) (op (op a a) x))) = (op a a) := by
  calc
    (op x (op (op (op (op a a) x) (op (op a a) x)) (op (op a a) x))) = (op a a) := (rule_1 op h x (op (op a a) x) (op a a))

#print axioms candidate_9_left_inverse

theorem candidate_9_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op x x) x)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op x x) x)) = (op a a) := (rule_12 op h (op a a) x x (op (op (op a a) x) (op (op x x) x)))

#print axioms candidate_9_right_inverse

theorem candidate_9_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op (op (op a a) y) (op (op x x) x)) = (op x y) := by
  calc
    (op (op (op a a) y) (op (op x x) x)) = (op (op (op a a) (op (op x x) x)) y) := (rule_16 op h (op a a) y (op (op x x) x))
    (op (op (op a a) (op (op x x) x)) y) = (op (op a a) (op y x)) := (rule_27 op h (op a a) x x y)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_9_recover_source

theorem candidate_10_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_10_zero_independent

theorem candidate_10_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_10_neg_independent

theorem candidate_10_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y x : A) : (op y (op (op y x) y)) = (op y (op (op y x) y)) := by
  calc
    (op y (op (op y x) y)) = (op y (op (op y x) y)) := (rule_10 op h y (op y x) y)

#print axioms candidate_10_add_independent

theorem candidate_10_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y x : A) : (op y (op (op y x) y)) = (op x (op (op x y) x)) := by
  calc
    (op y (op (op y x) y)) = (op x (op (op x y) x)) := (rule_38 op h y y x x (op y (op (op y x) y)))

#print axioms candidate_10_addition_commutative

theorem candidate_10_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x (op a a)) x)) = x := by
  calc
    (op x (op (op x (op a a)) x)) = (op a (op a x)) := (rule_28 op h x a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_10_left_identity

theorem candidate_10_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op (op a a) x) (op a a))) = x := by
  calc
    (op (op a a) (op (op (op a a) x) (op a a))) = x := (rule_14 op h a (op a a) x (op (op a a) (op (op (op a a) x) (op a a))))

#print axioms candidate_10_right_identity

theorem candidate_10_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x (op (op a a) x)) x)) = (op a a) := by
  calc
    (op x (op (op x (op (op a a) x)) x)) = (op a a) := (rule_1 op h x x (op a a))

#print axioms candidate_10_left_inverse

theorem candidate_10_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op (op (op a a) x) x) (op (op a a) x))) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op (op (op a a) x) x) (op (op a a) x))) = (op a a) := (rule_12 op h (op a a) x (op (op a a) x) (op (op (op a a) x) (op (op (op (op a a) x) x) (op (op a a) x))))

#print axioms candidate_10_right_inverse

theorem candidate_10_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op (op (op a a) y) (op (op (op (op a a) y) x) (op (op a a) y))) = (op x y) := by
  calc
    (op (op (op a a) y) (op (op (op (op a a) y) x) (op (op a a) y))) = (op (op (op a a) (op (op (op (op a a) y) x) (op (op a a) y))) y) := (rule_16 op h (op a a) y (op (op (op (op a a) y) x) (op (op a a) y)))
    (op (op (op a a) (op (op (op (op a a) y) x) (op (op a a) y))) y) = (op (op a a) (op y x)) := (rule_27 op h (op a a) (op (op a a) y) x y)
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_10_recover_source

theorem candidate_11_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_11_zero_independent

theorem candidate_11_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a a) x) = (op (op b b) x) := by
  calc
    (op (op a a) x) = (op (op b b) x) := (rule_17 op h a x b (op (op a a) x))

#print axioms candidate_11_neg_independent

theorem candidate_11_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y x : A) : (op y (op (op y y) x)) = (op y (op (op y y) x)) := by
  calc
    (op y (op (op y y) x)) = (op y (op (op y y) x)) := (rule_32 op h y y x y (op y (op (op y y) x)))

#print axioms candidate_11_add_independent

theorem candidate_11_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y x : A) : (op y (op (op y y) x)) = (op x (op (op x x) y)) := by
  calc
    (op y (op (op y y) x)) = (op x (op (op y y) y)) := (rule_10 op h y (op y y) x)
    (op x (op (op y y) y)) = (op x (op (op x x) y)) := (rule_30 op h x y y x (op x (op (op y y) y)))

#print axioms candidate_11_addition_commutative

theorem candidate_11_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (z y x : A) : (op z (op (op z z) (op y (op (op y y) x)))) = (op (op z (op (op z z) y)) (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x)) := by
  calc
    (op z (op (op z z) (op y (op (op y y) x)))) = (op (op y (op (op y y) x)) (op (op z z) z)) := (rule_10 op h z (op z z) (op y (op (op y y) x)))
    (op (op y (op (op y y) x)) (op (op z z) z)) = (op y (op (op (op z z) z) x)) := (rule_23 op h y y x (op (op z z) z))
    (op y (op (op (op z z) z) x)) = (op x (op (op (op z z) z) y)) := (rule_10 op h y (op (op z z) z) x)
    (op x (op (op (op z z) z) y)) = (op x (op (op (op z z) y) z)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op z z) z y))
    (op x (op (op (op z z) y) z)) = (op x (op (op (op z y) z) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_16 op h z z y))
    (op x (op (op (op z y) z) z)) = (op x (op (op (op z z) y) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_16 op h z z y).symm)
    (op x (op (op (op z z) y) z)) = (op x (op (op (op (op z (op (op z z) y)) (op y (op (op z z) y))) z) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_22 op h z z y (op (op z z) y)).symm)
    (op x (op (op (op (op z (op (op z z) y)) (op y (op (op z z) y))) z) z)) = (op x (op (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) y) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_25 op h (op z (op (op z z) y)) z (op (op z z) y) y).symm)
    (op x (op (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) y) z)) = (op y (op (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x) z)) := (rule_39 op h y (op (op z (op (op z z) y)) (op z (op (op z z) y))) x z).symm
    (op y (op (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x) z)) = (op z (op (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x) y)) := (rule_10 op h z (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x) y).symm
    (op z (op (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x) y)) = (op (op z (op (op z z) y)) (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x)) := (rule_23 op h z z y (op (op (op z (op (op z z) y)) (op z (op (op z z) y))) x)).symm

#print axioms candidate_11_addition_associative

theorem candidate_11_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x x) (op a a))) = x := by
  calc
    (op x (op (op x x) (op a a))) = (op (op a a) (op (op x x) x)) := (rule_10 op h x (op x x) (op a a))
    (op (op a a) (op (op x x) x)) = x := (rule_14 op h a x x (op (op a a) (op (op x x) x)))

#print axioms candidate_11_left_identity

theorem candidate_11_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op (op a a) (op a a)) x)) = x := by
  calc
    (op (op a a) (op (op (op a a) (op a a)) x)) = (op x (op (op a a) (op a a))) := (rule_15 op h a (op (op a a) (op a a)) x (op (op a a) (op (op (op a a) (op a a)) x)))
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_11_right_identity

theorem candidate_11_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x x) (op (op a a) x))) = (op a a) := by
  calc
    (op x (op (op x x) (op (op a a) x))) = (op (op a a) (op x x)) := (rule_4 op h x (op x x) (op a a))
    (op (op a a) (op x x)) = (op a a) := (rule_6 op h (op a a) x (op (op a a) (op x x)))

#print axioms candidate_11_left_inverse

theorem candidate_11_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a a) x) (op (op (op (op a a) x) (op (op a a) x)) x)) = (op a a) := by
  calc
    (op (op (op a a) x) (op (op (op (op a a) x) (op (op a a) x)) x)) = (op (op a a) (op (op (op a a) x) (op (op a a) x))) := (rule_3 op h (op a a) x (op (op (op a a) x) (op (op a a) x)))
    (op (op a a) (op (op (op a a) x) (op (op a a) x))) = (op a a) := (rule_6 op h (op a a) (op (op a a) x) (op (op a a) (op (op (op a a) x) (op (op a a) x))))

#print axioms candidate_11_right_inverse

theorem candidate_11_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op (op (op a a) y) (op (op (op (op a a) y) (op (op a a) y)) x)) = (op x y) := by
  calc
    (op (op (op a a) y) (op (op (op (op a a) y) (op (op a a) y)) x)) = (op (op (op a a) (op (op (op (op a a) y) (op (op a a) y)) x)) y) := (rule_16 op h (op a a) y (op (op (op (op a a) y) (op (op a a) y)) x))
    (op (op (op a a) (op (op (op (op a a) y) (op (op a a) y)) x)) y) = (op (op a a) (op y x)) := (rule_35 op h (op a a) (op (op a a) y) x y (op (op (op a a) (op (op (op (op a a) y) (op (op a a) y)) x)) y))
    (op (op a a) (op y x)) = (op x y) := (rule_15 op h a y x (op (op a a) (op y x)))

#print axioms candidate_11_recover_source

theorem candidate_12_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_12_zero_independent

theorem candidate_12_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_12_neg_independent

theorem candidate_12_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y b : A) : (op a (op (op a x) y)) = (op b (op (op b x) y)) := by
  calc
    (op a (op (op a x) y)) = (op b (op (op b x) y)) := (rule_37 op h a x y b (op a (op (op a x) y)))

#print axioms candidate_12_add_independent

theorem candidate_12_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y : A) : (op a (op (op a x) y)) = (op a (op (op a y) x)) := by
  calc
    (op a (op (op a x) y)) = (op a (op (op a y) x)) := congrArg (fun hole => (op a hole)) ((rule_16 op h a y x).symm)

#print axioms candidate_12_addition_commutative

theorem candidate_12_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y z : A) : (op a (op (op a (op a (op (op a x) y))) z)) = (op a (op (op a x) (op a (op (op a y) z)))) := by
  calc
    (op a (op (op a (op a (op (op a x) y))) z)) = (op a (op (op (op a x) y) z)) := (rule_28 op h a a (op (op a x) y) z)
    (op a (op (op (op a x) y) z)) = (op a (op (op (op a y) x) z)) := congrArg (fun hole => (op a (op hole z))) ((rule_16 op h a y x).symm)
    (op a (op (op (op a y) x) z)) = (op a (op (op (op a y) z) x)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a y) z x).symm)
    (op a (op (op (op a y) z) x)) = (op x (op (op (op a y) z) a)) := (rule_10 op h x (op (op a y) z) a).symm
    (op x (op (op (op a y) z) a)) = (op (op a (op (op a x) a)) (op (op a y) z)) := (rule_23 op h a x a (op (op a y) z)).symm
    (op (op a (op (op a x) a)) (op (op a y) z)) = (op (op a (op (op a y) z)) (op (op a x) a)) := (rule_16 op h a (op (op a y) z) (op (op a x) a)).symm
    (op (op a (op (op a y) z)) (op (op a x) a)) = (op a (op (op a x) (op a (op (op a y) z)))) := (rule_10 op h a (op a x) (op a (op (op a y) z))).symm

#print axioms candidate_12_addition_associative

theorem candidate_12_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op a a)) x)) = x := by
  calc
    (op a (op (op a (op a a)) x)) = (op a (op a x)) := (rule_28 op h a a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_12_left_identity

theorem candidate_12_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op a a))) = x := by
  calc
    (op a (op (op a x) (op a a))) = (op a (op a x)) := (rule_4 op h a (op a x) a)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_12_right_identity

theorem candidate_12_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op (op a x) a)) x)) = (op a a) := by
  calc
    (op a (op (op a (op (op a x) a)) x)) = (op (op a x) (op a x)) := (rule_28 op h a (op a x) a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_12_left_inverse

theorem candidate_12_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op (op a x) a))) = (op a a) := by
  calc
    (op a (op (op a x) (op (op a x) a))) = (op (op a x) (op a x)) := (rule_4 op h a (op a x) (op a x))
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_12_right_inverse

theorem candidate_12_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x y : A) : (op a (op (op a x) (op (op a y) a))) = (op x y) := by
  calc
    (op a (op (op a x) (op (op a y) a))) = (op (op a y) (op a x)) := (rule_4 op h a (op a x) (op a y))
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_12_recover_source

theorem candidate_13_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_13_zero_independent

theorem candidate_13_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_13_neg_independent

theorem candidate_13_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x b : A) : (op a (op (op a y) x)) = (op b (op (op b y) x)) := by
  calc
    (op a (op (op a y) x)) = (op b (op (op b y) x)) := (rule_37 op h a y x b (op a (op (op a y) x)))

#print axioms candidate_13_add_independent

theorem candidate_13_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op a (op (op a y) x)) = (op a (op (op a x) y)) := by
  calc
    (op a (op (op a y) x)) = (op a (op (op a x) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h a y x))

#print axioms candidate_13_addition_commutative

theorem candidate_13_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a z y x : A) : (op a (op (op a z) (op a (op (op a y) x)))) = (op a (op (op a (op a (op (op a z) y))) x)) := by
  calc
    (op a (op (op a z) (op a (op (op a y) x)))) = (op (op a (op (op a y) x)) (op (op a z) a)) := (rule_10 op h a (op a z) (op a (op (op a y) x)))
    (op (op a (op (op a y) x)) (op (op a z) a)) = (op y (op (op (op a z) a) x)) := (rule_23 op h a y x (op (op a z) a))
    (op y (op (op (op a z) a) x)) = (op x (op (op (op a z) a) y)) := (rule_10 op h y (op (op a z) a) x)
    (op x (op (op (op a z) a) y)) = (op a (op (op (op a z) x) y)) := (rule_39 op h x (op a z) a y)
    (op a (op (op (op a z) x) y)) = (op a (op (op (op a x) z) y)) := congrArg (fun hole => (op a (op hole y))) ((rule_16 op h a z x))
    (op a (op (op (op a x) z) y)) = (op a (op (op (op a x) y) z)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a x) z y))
    (op a (op (op (op a x) y) z)) = (op a (op (op (op a x) z) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a x) z y).symm)
    (op a (op (op (op a x) z) y)) = (op a (op (op (op a z) x) y)) := congrArg (fun hole => (op a (op hole y))) ((rule_16 op h a z x).symm)
    (op a (op (op (op a z) x) y)) = (op a (op (op (op a z) y) x)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a z) y x).symm)
    (op a (op (op (op a z) y) x)) = (op a (op (op a (op a (op (op a z) y))) x)) := (rule_28 op h a a (op (op a z) y) x).symm

#print axioms candidate_13_addition_associative

theorem candidate_13_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op a a))) = x := by
  calc
    (op a (op (op a x) (op a a))) = (op a (op a x)) := (rule_4 op h a (op a x) a)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_13_left_identity

theorem candidate_13_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op a a)) x)) = x := by
  calc
    (op a (op (op a (op a a)) x)) = (op a (op a x)) := (rule_28 op h a a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_13_right_identity

theorem candidate_13_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a x) (op (op a x) a))) = (op a a) := by
  calc
    (op a (op (op a x) (op (op a x) a))) = (op (op a x) (op a x)) := (rule_4 op h a (op a x) (op a x))
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_13_left_inverse

theorem candidate_13_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op a (op (op a (op (op a x) a)) x)) = (op a a) := by
  calc
    (op a (op (op a (op (op a x) a)) x)) = (op (op a x) (op a x)) := (rule_28 op h a (op a x) a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_13_right_inverse

theorem candidate_13_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op a (op (op a (op (op a y) a)) x)) = (op x y) := by
  calc
    (op a (op (op a (op (op a y) a)) x)) = (op (op a y) (op a x)) := (rule_28 op h a (op a y) a x)
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_13_recover_source

theorem candidate_14_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_14_zero_independent

theorem candidate_14_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_14_neg_independent

theorem candidate_14_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y b : A) : (op x (op (op a a) y)) = (op x (op (op b b) y)) := by
  calc
    (op x (op (op a a) y)) = (op x (op (op b b) y)) := (rule_33 op h x a y b (op x (op (op a a) y)))

#print axioms candidate_14_add_independent

theorem candidate_14_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a a) y)) = (op y (op (op a a) x)) := by
  calc
    (op x (op (op a a) y)) = (op y (op (op a a) x)) := (rule_10 op h x (op a a) y)

#print axioms candidate_14_addition_commutative

theorem candidate_14_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y z : A) : (op (op x (op (op a a) y)) (op (op a a) z)) = (op x (op (op a a) (op y (op (op a a) z)))) := by
  calc
    (op (op x (op (op a a) y)) (op (op a a) z)) = (op (op x (op (op (op a a) z) y)) (op a a)) := (rule_25 op h x (op a a) y (op (op a a) z))
    (op (op x (op (op (op a a) z) y)) (op a a)) = (op x (op (op (op a a) z) y)) := (rule_6 op h (op x (op (op (op a a) z) y)) a (op (op x (op (op (op a a) z) y)) (op a a)))
    (op x (op (op (op a a) z) y)) = (op x (op (op (op a a) y) z)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op a a) z y))
    (op x (op (op (op a a) y) z)) = (op x (op (op (op a a) z) y)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op a a) z y).symm)
    (op x (op (op (op a a) z) y)) = (op y (op (op (op a a) z) x)) := (rule_10 op h y (op (op a a) z) x).symm
    (op y (op (op (op a a) z) x)) = (op (op y (op (op (op a a) z) x)) (op a a)) := (rule_6 op h (op y (op (op (op a a) z) x)) a (op (op y (op (op (op a a) z) x)) (op a a))).symm
    (op (op y (op (op (op a a) z) x)) (op a a)) = (op (op y (op (op a a) x)) (op (op a a) z)) := (rule_25 op h y (op a a) x (op (op a a) z)).symm
    (op (op y (op (op a a) x)) (op (op a a) z)) = (op (op y (op (op a a) z)) (op (op a a) x)) := (rule_16 op h y (op (op a a) z) (op (op a a) x)).symm
    (op (op y (op (op a a) z)) (op (op a a) x)) = (op x (op (op a a) (op y (op (op a a) z)))) := (rule_10 op h x (op a a) (op y (op (op a a) z))).symm

#print axioms candidate_14_addition_associative

theorem candidate_14_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op a a) x)) = x := by
  calc
    (op (op a a) (op (op a a) x)) = x := (rule_5 op h (op a a) x (op (op a a) (op (op a a) x)))

#print axioms candidate_14_left_identity

theorem candidate_14_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op a a))) = x := by
  calc
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_14_right_identity

theorem candidate_14_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a x) a) (op (op a a) x)) = (op a a) := by
  calc
    (op (op (op a x) a) (op (op a a) x)) = (op (op (op a x) (op (op a a) x)) a) := (rule_16 op h (op a x) a (op (op a a) x))
    (op (op (op a x) (op (op a a) x)) a) = (op (op a x) (op a x)) := (rule_29 op h (op a x) a a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_14_left_inverse

theorem candidate_14_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op (op a x) a))) = (op a a) := by
  calc
    (op x (op (op a a) (op (op a x) a))) = (op (op (op a x) a) (op (op a a) x)) := (rule_10 op h x (op a a) (op (op a x) a))
    (op (op (op a x) a) (op (op a a) x)) = (op (op (op a x) (op (op a a) x)) a) := (rule_16 op h (op a x) a (op (op a a) x))
    (op (op (op a x) (op (op a a) x)) a) = (op (op a x) (op a x)) := (rule_29 op h (op a x) a a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_14_right_inverse

theorem candidate_14_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a a) (op (op a y) a))) = (op x y) := by
  calc
    (op x (op (op a a) (op (op a y) a))) = (op (op (op a y) a) (op (op a a) x)) := (rule_10 op h x (op a a) (op (op a y) a))
    (op (op (op a y) a) (op (op a a) x)) = (op (op (op a y) (op (op a a) x)) a) := (rule_16 op h (op a y) a (op (op a a) x))
    (op (op (op a y) (op (op a a) x)) a) = (op (op a y) (op a x)) := (rule_29 op h (op a y) a a x)
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_14_recover_source

theorem candidate_15_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_15_zero_independent

theorem candidate_15_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_15_neg_independent

theorem candidate_15_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y b : A) : (op x (op (op a y) a)) = (op x (op (op b y) b)) := by
  calc
    (op x (op (op a y) a)) = (op a (op (op a y) x)) := (rule_10 op h x (op a y) a)
    (op a (op (op a y) x)) = (op a (op (op a x) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h a y x))
    (op a (op (op a x) y)) = (op b (op (op b x) y)) := (rule_37 op h a x y b (op a (op (op a x) y)))
    (op b (op (op b x) y)) = (op b (op (op b y) x)) := congrArg (fun hole => (op b hole)) ((rule_16 op h b y x).symm)
    (op b (op (op b y) x)) = (op x (op (op b y) b)) := (rule_10 op h x (op b y) b).symm

#print axioms candidate_15_add_independent

theorem candidate_15_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a y) a)) = (op y (op (op a x) a)) := by
  calc
    (op x (op (op a y) a)) = (op y (op (op a x) a)) := (rule_39 op h x a y a)

#print axioms candidate_15_addition_commutative

theorem candidate_15_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y z : A) : (op (op x (op (op a y) a)) (op (op a z) a)) = (op x (op (op a (op y (op (op a z) a))) a)) := by
  calc
    (op (op x (op (op a y) a)) (op (op a z) a)) = (op (op x (op (op (op a z) a) a)) (op a y)) := (rule_25 op h x (op a y) a (op (op a z) a))
    (op (op x (op (op (op a z) a) a)) (op a y)) = (op (op x (op (op (op a y) a) a)) (op a z)) := (rule_49 op h x (op a z) a a (op a y))
    (op (op x (op (op (op a y) a) a)) (op a z)) = (op (op a (op (op (op a y) a) x)) (op a z)) := congrArg (fun hole => (op hole (op a z))) ((rule_10 op h x (op (op a y) a) a))
    (op (op a (op (op (op a y) a) x)) (op a z)) = (op z (op (op (op a y) a) x)) := (rule_11 op h a (op (op (op a y) a) x) z)
    (op z (op (op (op a y) a) x)) = (op x (op (op (op a y) a) z)) := (rule_10 op h z (op (op a y) a) x)
    (op x (op (op (op a y) a) z)) = (op a (op (op (op a y) x) z)) := (rule_39 op h x (op a y) a z)
    (op a (op (op (op a y) x) z)) = (op a (op (op (op a x) y) z)) := congrArg (fun hole => (op a (op hole z))) ((rule_16 op h a y x))
    (op a (op (op (op a x) y) z)) = (op a (op (op (op a x) z) y)) := congrArg (fun hole => (op a hole)) ((rule_16 op h (op a x) z y).symm)
    (op a (op (op (op a x) z) y)) = (op a (op (op (op a z) x) y)) := congrArg (fun hole => (op a (op hole y))) ((rule_16 op h a z x).symm)
    (op a (op (op (op a z) x) y)) = (op x (op (op (op a z) a) y)) := (rule_39 op h x (op a z) a y).symm
    (op x (op (op (op a z) a) y)) = (op y (op (op (op a z) a) x)) := (rule_10 op h y (op (op a z) a) x).symm
    (op y (op (op (op a z) a) x)) = (op a (op (op a (op y (op (op a z) a))) x)) := (rule_28 op h a y (op (op a z) a) x).symm
    (op a (op (op a (op y (op (op a z) a))) x)) = (op x (op (op a (op y (op (op a z) a))) a)) := (rule_10 op h x (op a (op y (op (op a z) a))) a).symm

#print axioms candidate_15_addition_associative

theorem candidate_15_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op a x) a)) = x := by
  calc
    (op (op a a) (op (op a x) a)) = x := (rule_14 op h a a x (op (op a a) (op (op a x) a)))

#print axioms candidate_15_left_identity

theorem candidate_15_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a (op a a)) a)) = x := by
  calc
    (op x (op (op a (op a a)) a)) = (op a (op (op a (op a a)) x)) := (rule_10 op h x (op a (op a a)) a)
    (op a (op (op a (op a a)) x)) = (op a (op a x)) := (rule_28 op h a a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_15_right_identity

theorem candidate_15_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a x) a) (op (op a x) a)) = (op a a) := by
  calc
    (op (op (op a x) a) (op (op a x) a)) = (op a a) := (rule_7 op h (op (op a x) a) a (op (op (op a x) a) (op (op a x) a)))

#print axioms candidate_15_left_inverse

theorem candidate_15_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a (op (op a x) a)) a)) = (op a a) := by
  calc
    (op x (op (op a (op (op a x) a)) a)) = (op a (op (op a (op (op a x) a)) x)) := (rule_10 op h x (op a (op (op a x) a)) a)
    (op a (op (op a (op (op a x) a)) x)) = (op (op a x) (op a x)) := (rule_28 op h a (op a x) a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_15_right_inverse

theorem candidate_15_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op a (op (op a y) a)) a)) = (op x y) := by
  calc
    (op x (op (op a (op (op a y) a)) a)) = (op a (op (op a (op (op a y) a)) x)) := (rule_10 op h x (op a (op (op a y) a)) a)
    (op a (op (op a (op (op a y) a)) x)) = (op (op a y) (op a x)) := (rule_28 op h a (op a y) a x)
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_15_recover_source

theorem candidate_16_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_16_zero_independent

theorem candidate_16_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_16_neg_independent

theorem candidate_16_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x x) y)) = (op x (op (op x x) y)) := by
  calc
    (op x (op (op x x) y)) = (op x (op (op x x) y)) := (rule_32 op h x x y x (op x (op (op x x) y)))

#print axioms candidate_16_add_independent

theorem candidate_16_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x x) y)) = (op y (op (op y y) x)) := by
  calc
    (op x (op (op x x) y)) = (op x (op (op y y) y)) := (rule_30 op h x y y x (op x (op (op x x) y))).symm
    (op x (op (op y y) y)) = (op y (op (op y y) x)) := (rule_10 op h y (op y y) x).symm

#print axioms candidate_16_addition_commutative

theorem candidate_16_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op (op a a) (op a a)) x)) = x := by
  calc
    (op (op a a) (op (op (op a a) (op a a)) x)) = (op x (op (op a a) (op a a))) := (rule_15 op h a (op (op a a) (op a a)) x (op (op a a) (op (op (op a a) (op a a)) x)))
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_16_left_identity

theorem candidate_16_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x x) (op a a))) = x := by
  calc
    (op x (op (op x x) (op a a))) = (op (op a a) (op (op x x) x)) := (rule_10 op h x (op x x) (op a a))
    (op (op a a) (op (op x x) x)) = x := (rule_14 op h a x x (op (op a a) (op (op x x) x)))

#print axioms candidate_16_right_identity

theorem candidate_16_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a x) a) (op (op (op (op a x) a) (op (op a x) a)) x)) = (op a a) := by
  calc
    (op (op (op a x) a) (op (op (op (op a x) a) (op (op a x) a)) x)) = (op (op (op a x) (op (op (op (op a x) a) (op (op a x) a)) x)) a) := (rule_16 op h (op a x) a (op (op (op (op a x) a) (op (op a x) a)) x))
    (op (op (op a x) (op (op (op (op a x) a) (op (op a x) a)) x)) a) = (op (op a x) (op a x)) := (rule_35 op h (op a x) (op (op a x) a) x a (op (op (op a x) (op (op (op (op a x) a) (op (op a x) a)) x)) a))
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_16_left_inverse

theorem candidate_16_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x x) (op (op a x) a))) = (op a a) := by
  calc
    (op x (op (op x x) (op (op a x) a))) = (op (op (op a x) a) (op (op x x) x)) := (rule_10 op h x (op x x) (op (op a x) a))
    (op (op (op a x) a) (op (op x x) x)) = (op (op (op a x) (op (op x x) x)) a) := (rule_16 op h (op a x) a (op (op x x) x))
    (op (op (op a x) (op (op x x) x)) a) = (op (op a x) (op a x)) := (rule_27 op h (op a x) x x a)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_16_right_inverse

theorem candidate_16_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op x x) (op (op a y) a))) = (op x y) := by
  calc
    (op x (op (op x x) (op (op a y) a))) = (op (op (op a y) a) (op (op x x) x)) := (rule_10 op h x (op x x) (op (op a y) a))
    (op (op (op a y) a) (op (op x x) x)) = (op (op (op a y) (op (op x x) x)) a) := (rule_16 op h (op a y) a (op (op x x) x))
    (op (op (op a y) (op (op x x) x)) a) = (op (op a y) (op a x)) := (rule_27 op h (op a y) x x a)
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_16_recover_source

theorem candidate_17_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_17_zero_independent

theorem candidate_17_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_17_neg_independent

theorem candidate_17_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x y) x)) = (op x (op (op x y) x)) := by
  calc
    (op x (op (op x y) x)) = (op x (op (op x y) x)) := (rule_10 op h x (op x y) x)

#print axioms candidate_17_add_independent

theorem candidate_17_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op x y) x)) = (op y (op (op y x) y)) := by
  calc
    (op x (op (op x y) x)) = (op y (op (op y x) y)) := (rule_38 op h x x y y (op x (op (op x y) x)))

#print axioms candidate_17_addition_commutative

theorem candidate_17_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op (op a a) x) (op a a))) = x := by
  calc
    (op (op a a) (op (op (op a a) x) (op a a))) = x := (rule_14 op h a (op a a) x (op (op a a) (op (op (op a a) x) (op a a))))

#print axioms candidate_17_left_identity

theorem candidate_17_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x (op a a)) x)) = x := by
  calc
    (op x (op (op x (op a a)) x)) = (op a (op a x)) := (rule_28 op h x a a x)
    (op a (op a x)) = x := (rule_5 op h a x (op a (op a x)))

#print axioms candidate_17_right_identity

theorem candidate_17_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a x) a) (op (op (op (op a x) a) x) (op (op a x) a))) = (op a a) := by
  calc
    (op (op (op a x) a) (op (op (op (op a x) a) x) (op (op a x) a))) = (op (op (op a x) (op (op (op (op a x) a) x) (op (op a x) a))) a) := (rule_16 op h (op a x) a (op (op (op (op a x) a) x) (op (op a x) a)))
    (op (op (op a x) (op (op (op (op a x) a) x) (op (op a x) a))) a) = (op (op a x) (op a x)) := (rule_27 op h (op a x) (op (op a x) a) x a)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_17_left_inverse

theorem candidate_17_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op x (op (op a x) a)) x)) = (op a a) := by
  calc
    (op x (op (op x (op (op a x) a)) x)) = (op (op a x) (op a x)) := (rule_28 op h x (op a x) a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_17_right_inverse

theorem candidate_17_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op x (op (op a y) a)) x)) = (op x y) := by
  calc
    (op x (op (op x (op (op a y) a)) x)) = (op (op a y) (op a x)) := (rule_28 op h x (op a y) a x)
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_17_recover_source

theorem candidate_18_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_18_zero_independent

theorem candidate_18_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_18_neg_independent

theorem candidate_18_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op y y) y)) = (op x (op (op y y) y)) := by
  calc
    (op x (op (op y y) y)) = (op x (op (op y y) y)) := (rule_30 op h x y y y (op x (op (op y y) y)))

#print axioms candidate_18_add_independent

theorem candidate_18_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y : A) : (op x (op (op y y) y)) = (op y (op (op x x) x)) := by
  calc
    (op x (op (op y y) y)) = (op x (op (op x x) y)) := (rule_30 op h x y y x (op x (op (op y y) y)))
    (op x (op (op x x) y)) = (op y (op (op x x) x)) := (rule_10 op h y (op x x) x).symm

#print axioms candidate_18_addition_commutative

theorem candidate_18_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x y z : A) : (op (op x (op (op y y) y)) (op (op z z) z)) = (op x (op (op (op y (op (op z z) z)) (op y (op (op z z) z))) (op y (op (op z z) z)))) := by
  calc
    (op (op x (op (op y y) y)) (op (op z z) z)) = (op (op x (op (op (op z z) z) y)) (op y y)) := (rule_25 op h x (op y y) y (op (op z z) z))
    (op (op x (op (op (op z z) z) y)) (op y y)) = (op x (op (op (op z z) z) y)) := (rule_6 op h (op x (op (op (op z z) z) y)) y (op (op x (op (op (op z z) z) y)) (op y y)))
    (op x (op (op (op z z) z) y)) = (op x (op (op (op z z) y) z)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op z z) z y))
    (op x (op (op (op z z) y) z)) = (op x (op (op (op z y) z) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_16 op h z z y))
    (op x (op (op (op z y) z) z)) = (op x (op (op (op z z) y) z)) := congrArg (fun hole => (op x (op hole z))) ((rule_16 op h z z y).symm)
    (op x (op (op (op z z) y) z)) = (op x (op (op (op z z) z) y)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op z z) z y).symm)
    (op x (op (op (op z z) z) y)) = (op x (op (op (op y (op (op z z) z)) (op y (op (op z z) z))) (op y (op (op z z) z)))) := congrArg (fun hole => (op x hole)) ((rule_8 op h (op y (op (op z z) z)) y (op (op z z) z)).symm)

#print axioms candidate_18_addition_associative

theorem candidate_18_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op x x) x)) = x := by
  calc
    (op (op a a) (op (op x x) x)) = x := (rule_14 op h a x x (op (op a a) (op (op x x) x)))

#print axioms candidate_18_left_identity

theorem candidate_18_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op (op a a) (op a a)) (op a a))) = x := by
  calc
    (op x (op (op (op a a) (op a a)) (op a a))) = (op (op a a) (op (op (op a a) (op a a)) x)) := (rule_10 op h x (op (op a a) (op a a)) (op a a))
    (op (op a a) (op (op (op a a) (op a a)) x)) = (op x (op (op a a) (op a a))) := (rule_15 op h a (op (op a a) (op a a)) x (op (op a a) (op (op (op a a) (op a a)) x)))
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_18_right_identity

theorem candidate_18_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a x) a) (op (op x x) x)) = (op a a) := by
  calc
    (op (op (op a x) a) (op (op x x) x)) = (op (op (op a x) (op (op x x) x)) a) := (rule_16 op h (op a x) a (op (op x x) x))
    (op (op (op a x) (op (op x x) x)) a) = (op (op a x) (op a x)) := (rule_27 op h (op a x) x x a)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_18_left_inverse

theorem candidate_18_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op (op (op a x) a) (op (op a x) a)) (op (op a x) a))) = (op a a) := by
  calc
    (op x (op (op (op (op a x) a) (op (op a x) a)) (op (op a x) a))) = (op (op (op a x) a) (op (op (op (op a x) a) (op (op a x) a)) x)) := (rule_10 op h x (op (op (op a x) a) (op (op a x) a)) (op (op a x) a))
    (op (op (op a x) a) (op (op (op (op a x) a) (op (op a x) a)) x)) = (op (op (op a x) (op (op (op (op a x) a) (op (op a x) a)) x)) a) := (rule_16 op h (op a x) a (op (op (op (op a x) a) (op (op a x) a)) x))
    (op (op (op a x) (op (op (op (op a x) a) (op (op a x) a)) x)) a) = (op (op a x) (op a x)) := (rule_35 op h (op a x) (op (op a x) a) x a (op (op (op a x) (op (op (op (op a x) a) (op (op a x) a)) x)) a))
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_18_right_inverse

theorem candidate_18_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a y : A) : (op x (op (op (op (op a y) a) (op (op a y) a)) (op (op a y) a))) = (op x y) := by
  calc
    (op x (op (op (op (op a y) a) (op (op a y) a)) (op (op a y) a))) = (op (op (op a y) a) (op (op (op (op a y) a) (op (op a y) a)) x)) := (rule_10 op h x (op (op (op a y) a) (op (op a y) a)) (op (op a y) a))
    (op (op (op a y) a) (op (op (op (op a y) a) (op (op a y) a)) x)) = (op (op (op a y) (op (op (op (op a y) a) (op (op a y) a)) x)) a) := (rule_16 op h (op a y) a (op (op (op (op a y) a) (op (op a y) a)) x))
    (op (op (op a y) (op (op (op (op a y) a) (op (op a y) a)) x)) a) = (op (op a y) (op a x)) := (rule_35 op h (op a y) (op (op a y) a) x a (op (op (op a y) (op (op (op (op a y) a) (op (op a y) a)) x)) a))
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_18_recover_source

theorem candidate_19_zero_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a b : A) : (op a a) = (op b b) := by
  calc
    (op a a) = (op b b) := (rule_7 op h a b (op a a))

#print axioms candidate_19_zero_independent

theorem candidate_19_neg_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x b : A) : (op (op a x) a) = (op (op b x) b) := by
  calc
    (op (op a x) a) = (op (op b x) b) := (rule_20 op h a x b (op (op a x) a))

#print axioms candidate_19_neg_independent

theorem candidate_19_add_independent {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y a x b : A) : (op y (op (op a a) x)) = (op y (op (op b b) x)) := by
  calc
    (op y (op (op a a) x)) = (op y (op (op b b) x)) := (rule_33 op h y a x b (op y (op (op a a) x)))

#print axioms candidate_19_add_independent

theorem candidate_19_addition_commutative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (y a x : A) : (op y (op (op a a) x)) = (op x (op (op a a) y)) := by
  calc
    (op y (op (op a a) x)) = (op x (op (op a a) y)) := (rule_10 op h y (op a a) x)

#print axioms candidate_19_addition_commutative

theorem candidate_19_addition_associative {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (z a y x : A) : (op z (op (op a a) (op y (op (op a a) x)))) = (op (op z (op (op a a) y)) (op (op a a) x)) := by
  calc
    (op z (op (op a a) (op y (op (op a a) x)))) = (op (op y (op (op a a) x)) (op (op a a) z)) := (rule_10 op h z (op a a) (op y (op (op a a) x)))
    (op (op y (op (op a a) x)) (op (op a a) z)) = (op (op y (op (op (op a a) z) x)) (op a a)) := (rule_25 op h y (op a a) x (op (op a a) z))
    (op (op y (op (op (op a a) z) x)) (op a a)) = (op y (op (op (op a a) z) x)) := (rule_6 op h (op y (op (op (op a a) z) x)) a (op (op y (op (op (op a a) z) x)) (op a a)))
    (op y (op (op (op a a) z) x)) = (op x (op (op (op a a) z) y)) := (rule_10 op h y (op (op a a) z) x)
    (op x (op (op (op a a) z) y)) = (op x (op (op (op a a) y) z)) := congrArg (fun hole => (op x hole)) ((rule_16 op h (op a a) z y))
    (op x (op (op (op a a) y) z)) = (op z (op (op (op a a) y) x)) := (rule_10 op h z (op (op a a) y) x).symm
    (op z (op (op (op a a) y) x)) = (op (op z (op (op (op a a) y) x)) (op a a)) := (rule_6 op h (op z (op (op (op a a) y) x)) a (op (op z (op (op (op a a) y) x)) (op a a))).symm
    (op (op z (op (op (op a a) y) x)) (op a a)) = (op (op z (op (op a a) x)) (op (op a a) y)) := (rule_25 op h z (op a a) x (op (op a a) y)).symm
    (op (op z (op (op a a) x)) (op (op a a) y)) = (op (op z (op (op a a) y)) (op (op a a) x)) := (rule_16 op h z (op (op a a) y) (op (op a a) x)).symm

#print axioms candidate_19_addition_associative

theorem candidate_19_left_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op a a))) = x := by
  calc
    (op x (op (op a a) (op a a))) = x := (rule_6 op h x (op a a) (op x (op (op a a) (op a a))))

#print axioms candidate_19_left_identity

theorem candidate_19_right_identity {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op a a) (op (op a a) x)) = x := by
  calc
    (op (op a a) (op (op a a) x)) = x := (rule_5 op h (op a a) x (op (op a a) (op (op a a) x)))

#print axioms candidate_19_right_identity

theorem candidate_19_left_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (x a : A) : (op x (op (op a a) (op (op a x) a))) = (op a a) := by
  calc
    (op x (op (op a a) (op (op a x) a))) = (op (op (op a x) a) (op (op a a) x)) := (rule_10 op h x (op a a) (op (op a x) a))
    (op (op (op a x) a) (op (op a a) x)) = (op (op (op a x) (op (op a a) x)) a) := (rule_16 op h (op a x) a (op (op a a) x))
    (op (op (op a x) (op (op a a) x)) a) = (op (op a x) (op a x)) := (rule_29 op h (op a x) a a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_19_left_inverse

theorem candidate_19_right_inverse {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a x : A) : (op (op (op a x) a) (op (op a a) x)) = (op a a) := by
  calc
    (op (op (op a x) a) (op (op a a) x)) = (op (op (op a x) (op (op a a) x)) a) := (rule_16 op h (op a x) a (op (op a a) x))
    (op (op (op a x) (op (op a a) x)) a) = (op (op a x) (op a x)) := (rule_29 op h (op a x) a a x)
    (op (op a x) (op a x)) = (op a a) := (rule_3 op h a x a)

#print axioms candidate_19_right_inverse

theorem candidate_19_recover_source {A : Type u} (op : A → A → A)
    (h : ∀ x y z : A, x = (op y (op z (op x (op y z)))))
    (a y x : A) : (op (op (op a y) a) (op (op a a) x)) = (op x y) := by
  calc
    (op (op (op a y) a) (op (op a a) x)) = (op (op (op a y) (op (op a a) x)) a) := (rule_16 op h (op a y) a (op (op a a) x))
    (op (op (op a y) (op (op a a) x)) a) = (op (op a y) (op a x)) := (rule_29 op h (op a y) a a x)
    (op (op a y) (op a x)) = (op x y) := (rule_11 op h a y x)

#print axioms candidate_19_recover_source
