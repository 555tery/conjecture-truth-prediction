import Lean
universe u
namespace TarskiATP
variable {M : Type u} (op : M → M → M)
set_option maxHeartbeats 1000000 in
theorem candidate001_zero_left (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op a (op (op a (op a a)) x)) = x := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate001_zero_left

set_option maxHeartbeats 1000000 in
theorem candidate001_zero_right (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op a (op (op a x) (op a a))) = x := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate001_zero_right

set_option maxHeartbeats 1000000 in
theorem candidate001_inv_right (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op a (op (op a x) (op (op a a) x))) = (op a a) := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate001_inv_right

set_option maxHeartbeats 1000000 in
theorem candidate001_comm (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x y : M) : (op a (op (op a x) y)) = (op a (op (op a y) x)) := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X1 v_X3)) = (op v_X3 v_X2) := by
    grind only
  have e5 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  have e6 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) v_X3) = (op (op v_X1 v_X3) v_X2) := by
    grind only
  grind only
#print axioms candidate001_comm

set_option maxHeartbeats 1000000 in
theorem candidate002_zero_left (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op a (op (op a x) (op a a))) = x := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate002_zero_left

set_option maxHeartbeats 1000000 in
theorem candidate002_zero_right (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op a (op (op a (op a a)) x)) = x := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate002_zero_right

set_option maxHeartbeats 1000000 in
theorem candidate002_inv_left (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op a (op (op a x) (op (op a a) x))) = (op a a) := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate002_inv_left

set_option maxHeartbeats 1000000 in
theorem candidate002_comm (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x y : M) : (op a (op (op a y) x)) = (op a (op (op a x) y)) := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X1 v_X3)) = (op v_X3 v_X2) := by
    grind only
  have e5 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  have e6 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) v_X3) = (op (op v_X1 v_X3) v_X2) := by
    grind only
  grind only
#print axioms candidate002_comm

set_option maxHeartbeats 1000000 in
theorem candidate003_zero_left (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op (op a a) (op (op a a) x)) = x := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate003_zero_left

set_option maxHeartbeats 1000000 in
theorem candidate003_inv_left (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op (op (op a a) x) (op (op a a) x)) = (op a a) := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  grind only
#print axioms candidate003_inv_left

set_option maxHeartbeats 1000000 in
theorem candidate003_inv_right (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x : M) : (op x (op (op a a) (op (op a a) x))) = (op a a) := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  grind only
#print axioms candidate003_inv_right

set_option maxHeartbeats 1000000 in
theorem candidate003_recovery (h : ∀ X Y Z : M, op Y (op Z (op X (op Y Z))) = X) (a x y : M) : (op x y) = (op x (op (op a a) (op (op a a) y))) := by
  have e0 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 (op v_X1 v_X2)))) = v_X3 := by
    grind only
  have e1 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op (op v_X2 (op v_X3 v_X1)) v_X2)) = v_X3 := by
    grind only
  have e2 (v_X1 v_X2 v_X3 : M) : (op (op v_X1 v_X2) (op v_X3 v_X2)) = (op v_X1 v_X3) := by
    grind only
  have e3 (v_X1 v_X2 v_X3 : M) : (op v_X1 (op v_X2 (op v_X3 v_X1))) = (op v_X3 v_X2) := by
    grind only
  have e4 (v_X1 v_X2 : M) : (op v_X1 (op v_X1 v_X2)) = v_X2 := by
    grind only
  grind only
#print axioms candidate003_recovery

end TarskiATP
