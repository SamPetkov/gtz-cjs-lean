import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators Matrix

namespace GtzCjs

/-- A weighted isotropic frame `(a, w)` in `ℝ^r` of size `n`:
`w_i > 0`, `∑ w_i ≤ 1`, and `∑ w_i ⟨a_i, x⟩^2 = ‖x‖^2` for all `x ∈ ℝ^r`. -/
def IsWeightedFrame (n r : ℕ) (a : Fin n → Fin r → ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ (∑ i, w i ≤ 1) ∧
  (∀ x : Fin r → ℝ, ∑ i, w i * (∑ j, a i j * x j) ^ 2 = ∑ j, (x j) ^ 2)

/-- Weighted GTZ property at squared-singular-value threshold `μ`:
every `n`-row rank-`r` weighted frame admits an `r`-subset `I` whose unweighted
Gram matrix dominates `μ • I_r`. -/
def GtzWeightedAt (n r : ℕ) (μ : ℝ) : Prop :=
  ∀ (a : Fin n → Fin r → ℝ) (w : Fin n → ℝ), IsWeightedFrame n r a w →
    ∃ I : Finset (Fin n), I.card = r ∧
      ∀ x : Fin r → ℝ, μ * (∑ j, (x j) ^ 2) ≤ ∑ i ∈ I, (∑ j, a i j * x j) ^ 2

/-- Standard unweighted matrix condition: `U ∈ ℝ^{n × r}` has orthonormal columns `Uᵀ U = I_r`. -/
def IsOrthonormalCols {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1

/-- Row submatrix indexed by an ordered embedding `e : Fin r ↪ Fin n`. -/
def rowSubmatrix {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (e : Fin r ↪ Fin n) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => U (e i) j

lemma isOrthonormalCols_iff_sum_sq {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    IsOrthonormalCols U ↔
      ∀ x : Fin r → ℝ, ∑ i : Fin n, (∑ j : Fin r, U i j * x j) ^ 2 = ∑ j : Fin r, (x j) ^ 2 := by
  constructor
  · intro hU x
    have h1 : ∀ j k : Fin r, ∑ i : Fin n, U i j * U i k = if j = k then (1 : ℝ) else 0 := by
      intro j k
      have hjk := congr_fun (congr_fun hU j) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hjk
    calc
      ∑ i : Fin n, (∑ j : Fin r, U i j * x j) ^ 2
          = ∑ i : Fin n, ∑ j : Fin r, ∑ k : Fin r, (U i j * U i k) * (x j * x k) := by
            congr 1; ext i
            rw [sq, Finset.sum_mul]
            congr 1; ext j
            rw [Finset.mul_sum]
            congr 1; ext k; ring
      _ = ∑ j : Fin r, ∑ k : Fin r, (∑ i : Fin n, U i j * U i k) * (x j * x k) := by
            rw [Finset.sum_comm]
            congr 1; ext j
            rw [Finset.sum_comm]
            congr 1; ext k
            rw [Finset.sum_mul]
      _ = ∑ j : Fin r, ∑ k : Fin r, (if j = k then (1 : ℝ) else 0) * (x j * x k) := by
            congr 1; ext j; congr 1; ext k; rw [h1 j k]
      _ = ∑ j : Fin r, (x j) ^ 2 := by
            congr 1; ext j
            simp [sq]
  · intro h
    ext j k
    have hpol : ∀ x y : Fin r → ℝ,
        ∑ i : Fin n, (∑ a, U i a * x a) * (∑ b, U i b * y b) = ∑ a : Fin r, x a * y a := by
      intro x y
      have hadd := h (fun a => x a + y a)
      have hx := h x
      have hy := h y
      have hlin : ∀ i : Fin n, ∑ a, U i a * (x a + y a) = (∑ a, U i a * x a) + (∑ a, U i a * y a) := by
        intro i; rw [← Finset.sum_add_distrib]; congr 1; ext a; ring
      simp_rw [hlin] at hadd
      have hlhs : ∑ i : Fin n, ((∑ a, U i a * x a) + (∑ a, U i a * y a)) ^ 2 =
          (∑ i, (∑ a, U i a * x a) ^ 2) + 2 * (∑ i, (∑ a, U i a * x a) * (∑ b, U i b * y b)) +
          (∑ i, (∑ a, U i a * y a) ^ 2) := by
        have : ∀ i : Fin n, ((∑ a, U i a * x a) + (∑ a, U i a * y a)) ^ 2 =
            (∑ a, U i a * x a) ^ 2 + 2 * ((∑ a, U i a * x a) * (∑ b, U i b * y b)) +
            (∑ a, U i a * y a) ^ 2 := fun i => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hrhs : ∑ a : Fin r, (x a + y a) ^ 2 =
          (∑ a, (x a) ^ 2) + 2 * (∑ a, x a * y a) + (∑ a, (y a) ^ 2) := by
        have : ∀ a : Fin r, (x a + y a) ^ 2 = (x a) ^ 2 + 2 * (x a * y a) + (y a) ^ 2 := fun a => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have := hpol (Pi.single j 1) (Pi.single k 1)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using this

/-- If a square matrix `B ∈ ℝ^{r × r}` satisfies `‖B x‖₂² ≥ μ ‖x‖₂²` for all `x` with `μ > 0`,
then `B` is nonsingular (`IsUnit B.det`) and `‖B⁻¹ y‖₂² ≤ (1 / μ) ‖y‖₂²` for all `y`. -/
lemma nonsingular_and_inv_bound {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hB : ∀ x : Fin r → ℝ, μ * (∑ j, (x j) ^ 2) ≤ ∑ i, (B.mulVec x i) ^ 2) :
    IsUnit B.det ∧
      ∀ y : Fin r → ℝ, ∑ j, (B⁻¹.mulVec y j) ^ 2 ≤ (1 / μ) * ∑ i, (y i) ^ 2 := by
  have hinj : Function.Injective B.mulVec := by
    intro x₁ x₂ hx
    have hzero : B.mulVec (x₁ - x₂) = 0 := by
      rw [Matrix.mulVec_sub, hx, sub_self]
    have hle := hB (x₁ - x₂)
    simp only [hzero, Pi.zero_apply, Pi.sub_apply, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero] at hle
    have hsum_nonneg : 0 ≤ ∑ j, (x₁ j - x₂ j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsum_zero : ∑ j, (x₁ j - x₂ j) ^ 2 = 0 := by
      nlinarith
    ext j
    have hterm : (x₁ j - x₂ j) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x₁ k - x₂ k))).mp
        hsum_zero j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hterm]
  have hunit : IsUnit B.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have hbij : Function.Bijective (Matrix.toLin' B) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' B) hbij
    let C : Matrix (Fin r) (Fin r) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hBC : B * C = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      ext x; simp [e]
    exact isUnit_iff_exists_inv.mpr ⟨C, hBC⟩
  refine ⟨hunit, ?_⟩
  intro y
  have hmul : B.mulVec (B⁻¹.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
  have hle := hB (B⁻¹.mulVec y)
  rw [hmul] at hle
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hμ]
  linarith

/-- Bridge from `GtzWeightedAt n r μ` to the unweighted GTZ statement on `Matrix (Fin n) (Fin r) ℝ`. -/
theorem unweighted_of_gtzWeightedAt {n r : ℕ} {μ : ℝ} (hn : 0 < n) (hμ : 0 < μ)
    (hW : GtzWeightedAt n r μ) (U : Matrix (Fin n) (Fin r) ℝ) (hU : IsOrthonormalCols U) :
    ∃ e : Fin r ↪ Fin n,
      IsUnit (rowSubmatrix U e).det ∧
      ∀ y : Fin r → ℝ,
        ∑ j, ((rowSubmatrix U e)⁻¹.mulVec y j) ^ 2 ≤ ((n : ℝ) / μ) * ∑ i, (y i) ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let w : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
  let a : Fin n → Fin r → ℝ := fun i j => Real.sqrt (n : ℝ) * U i j
  have hframe : IsWeightedFrame n r a w := by
    refine ⟨fun _ => by positivity, ?_, ?_⟩
    · simp [w, div_eq_mul_inv, mul_inv_cancel₀ (ne_of_gt hnR)]
    · intro x
      have horth := (isOrthonormalCols_iff_sum_sq U).mp hU x
      calc
        ∑ i : Fin n, w i * (∑ j : Fin r, a i j * x j) ^ 2
            = ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * (Real.sqrt (n : ℝ) * ∑ j : Fin r, U i j * x j) ^ 2 := by
              congr 1; ext i; congr 2; rw [Finset.mul_sum]; congr 1; ext j; simp [a, mul_assoc]
        _ = ∑ i : Fin n, (∑ j : Fin r, U i j * x j) ^ 2 := by
              congr 1; ext i
              rw [mul_pow, Real.sq_sqrt (le_of_lt hnR)]
              field_simp [ne_of_gt hnR]
        _ = ∑ j : Fin r, (x j) ^ 2 := horth
  obtain ⟨I, hIcard, hIbound⟩ := hW a w hframe
  let eqv : Fin r ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
  let e : Fin r ↪ Fin n := ⟨fun k => (eqv k).1, fun k₁ k₂ h => eqv.injective (Subtype.ext h)⟩
  have hsub : ∀ x : Fin r → ℝ,
      (μ / (n : ℝ)) * (∑ j, (x j) ^ 2) ≤ ∑ i : Fin r, ((rowSubmatrix U e).mulVec x i) ^ 2 := by
    intro x
    have h1 := hIbound x
    have hsum_eq : ∑ i ∈ I, (∑ j : Fin r, a i j * x j) ^ 2 =
        (n : ℝ) * ∑ i : Fin r, ((rowSubmatrix U e).mulVec x i) ^ 2 := by
      have hbij : ∑ i ∈ I, (∑ j : Fin r, a i j * x j) ^ 2 =
          ∑ k : Fin r, (∑ j : Fin r, a (e k) j * x j) ^ 2 := by
        rw [← Finset.sum_coe_sort I (fun i => (∑ j : Fin r, a i j * x j) ^ 2)]
        exact (Equiv.sum_comp eqv (fun i : I => (∑ j : Fin r, a i.1 j * x j) ^ 2)).symm
      rw [hbij, Finset.mul_sum]
      congr 1; ext k
      have hrow : ∑ j : Fin r, a (e k) j * x j = Real.sqrt (n : ℝ) * ((rowSubmatrix U e).mulVec x k) := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        congr 1; ext j; simp [a, rowSubmatrix, mul_assoc]
      rw [hrow, mul_pow, Real.sq_sqrt (le_of_lt hnR)]
    rw [hsum_eq] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hnR]
    linarith
  have hμn : 0 < μ / (n : ℝ) := div_pos hμ hnR
  obtain ⟨hunit, hinv⟩ := nonsingular_and_inv_bound (rowSubmatrix U e) hμn hsub
  refine ⟨e, hunit, ?_⟩
  intro y
  have hy := hinv y
  rwa [one_div_div] at hy

end GtzCjs
