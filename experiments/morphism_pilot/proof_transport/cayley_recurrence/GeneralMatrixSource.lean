import Mathlib

open scoped Matrix

namespace GeneralMatrixSource

theorem quadratic_identity (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have h := Matrix.aeval_self_charpoly M
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  apply sub_eq_zero.mp
  calc
    M ^ 2 - (M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ)) =
        M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by abel
    _ = 0 := h

theorem stepTwo (M : Matrix (Fin 2) (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    M *ᵥ (M *ᵥ v) = M.trace • (M *ᵥ v) - M.det • v := by
  rw [Matrix.mulVec_mulVec, ← pow_two, quadratic_identity,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

#print axioms quadratic_identity

end GeneralMatrixSource
