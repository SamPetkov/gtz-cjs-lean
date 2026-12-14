import GtzCjs
open Matrix

example (n : ℕ) (hn : 4 ≤ n) (U : Matrix (Fin n) (Fin 3) ℝ)
    (hu : Uᵀ * U = 1) :
    ∃ e : Fin 3 ↪ Fin n, IsUnit (U.submatrix e id).det ∧
      ∀ y : Fin 3 → ℝ, (∑ i, ((U.submatrix e id)⁻¹.mulVec y i)^2) ≤
        (9 + Real.sqrt 41) / 12 * (n : ℝ) * ∑ i, (y i)^2 :=
  GtzCjs.gtz_unweighted_three (by omega) U hu


example (n : ℕ) (hn : 4 ≤ n) (U : Matrix (Fin n) (Fin (n - 3)) ℝ)
    (hu : Uᵀ * U = 1) :
    ∃ e : Fin (n - 3) ↪ Fin n, IsUnit (U.submatrix e id).det ∧
      ∀ y : Fin (n - 3) → ℝ, (∑ i, ((U.submatrix e id)⁻¹.mulVec y i)^2) ≤
        (9 + Real.sqrt 41) / 12 * (n : ℝ) * ∑ i, (y i)^2 :=
  GtzCjs.gtz_unweighted_corank_three (by omega) U hu
