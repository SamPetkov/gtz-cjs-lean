import GtzCjs.RankTwo

open scoped BigOperators Matrix

namespace GtzCjs

/-- The CJS threshold function `g(λ, r, μ; w)` for weighted large-row Schur-complement reduction. -/
noncomputable def gCjs (lam : ℝ) (r : ℕ) (mu w : ℝ) : ℝ :=
  lam * w * (mu + (r : ℝ) - 1 - lam + lam * w) / (mu - lam + (r : ℝ) * lam * w)

/-- Algebraic tangent-line concavity of `gCjs` (no calculus needed):
for `0 < λ < μ`, `r ≥ 2`, `w ≥ 0`, `w₀ ≥ 0`,
`g(w) ≤ g(w₀) + s * (w - w₀)` for an explicit slope `s` depending only on `(λ, r, μ, w₀)`. -/
lemma gCjs_le_tangent {lam mu w w₀ : ℝ} {r : ℕ}
    (hlam : 0 < lam) (hlt : lam < mu) (hr : 2 ≤ r) (hw : 0 ≤ w) (hw₀ : 0 ≤ w₀) :
    let a := mu - lam
    let b := (r : ℝ) * lam
    let slope := lam / (r : ℝ) +
      lam * (mu - lam) * ((r : ℝ) - 1) * (mu + (r : ℝ) - lam) / ((r : ℝ) * (a + b * w₀) ^ 2)
    gCjs lam r mu w ≤ gCjs lam r mu w₀ + slope * (w - w₀) := by
  intro a b slope
  have hrR : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have ha : 0 < a := sub_pos.mpr hlt
  have hb : 0 < b := mul_pos (by linarith) hlam
  have hden : 0 < a + b * w := by positivity
  have hden₀ : 0 < a + b * w₀ := by positivity
  have hident : gCjs lam r mu w - (gCjs lam r mu w₀ + slope * (w - w₀)) =
      -(lam ^ 2 * (mu - lam) * ((r : ℝ) - 1) * (mu + (r : ℝ) - lam) * (w - w₀) ^ 2) /
        ((a + b * w₀) ^ 2 * (a + b * w)) := by
    dsimp only [gCjs, slope, a, b] at *
    have h1 : mu - lam + (r : ℝ) * lam * w ≠ 0 := ne_of_gt hden
    have h2 : mu - lam + (r : ℝ) * lam * w₀ ≠ 0 := ne_of_gt hden₀
    have h3 : (r : ℝ) ≠ 0 := by linarith
    have h2sq : (mu - lam + (r : ℝ) * lam * w₀) ^ 2 ≠ 0 := pow_ne_zero 2 h2
    have h4 : (r : ℝ) * (mu - lam + (r : ℝ) * lam * w₀) ^ 2 ≠ 0 := mul_ne_zero h3 h2sq
    have h5 : (mu - lam + (r : ℝ) * lam * w₀) ^ 2 * (mu - lam + (r : ℝ) * lam * w) ≠ 0 := mul_ne_zero h2sq h1
    field_simp
    try ring
  have hnum_nonneg : 0 ≤ lam ^ 2 * (mu - lam) * ((r : ℝ) - 1) * (mu + (r : ℝ) - lam) * (w - w₀) ^ 2 := by
    have h1 : 0 ≤ mu - lam := by linarith
    have h2 : 0 ≤ (r : ℝ) - 1 := by linarith
    have h3 : 0 ≤ mu + (r : ℝ) - lam := by linarith
    positivity
  have hdiv_nonpos :
      -(lam ^ 2 * (mu - lam) * ((r : ℝ) - 1) * (mu + (r : ℝ) - lam) * (w - w₀) ^ 2) /
        ((a + b * w₀) ^ 2 * (a + b * w)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum_nonneg) (by positivity)
  linarith

/-- Jensen's inequality for `gCjs`: for `m ≥ 1` weights summing to `1`,
`∑_{i : Fin m} g(w_i) ≤ m * g(1 / m)`. -/
lemma sum_gCjs_le_uniform {m r : ℕ} {lam mu : ℝ} (hm : 0 < m)
    (hlam : 0 < lam) (hlt : lam < mu) (hr : 2 ≤ r)
    (w : Fin m → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ∑ i : Fin m, gCjs lam r mu (w i) ≤ (m : ℝ) * gCjs lam r mu (1 / (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let w₀ : ℝ := 1 / (m : ℝ)
  have hw₀ : 0 ≤ w₀ := by positivity
  let a := mu - lam
  let b := (r : ℝ) * lam
  let slope := lam / (r : ℝ) +
    lam * (mu - lam) * ((r : ℝ) - 1) * (mu + (r : ℝ) - lam) / ((r : ℝ) * (a + b * w₀) ^ 2)
  calc
    ∑ i : Fin m, gCjs lam r mu (w i)
        ≤ ∑ i : Fin m, (gCjs lam r mu w₀ + slope * (w i - w₀)) := by
          apply Finset.sum_le_sum; intro i _
          exact gCjs_le_tangent hlam hlt hr (hw_nonneg i) hw₀
    _ = (∑ _i : Fin m, gCjs lam r mu w₀) + slope * ∑ i : Fin m, (w i - w₀) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (m : ℝ) * gCjs lam r mu w₀ := by
          have hzero : ∑ i : Fin m, (w i - w₀) = 0 := by
            rw [Finset.sum_sub_distrib, hw_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            simp only [w₀, one_div]
            rw [mul_inv_cancel₀ (ne_of_gt hmR), sub_self]
          simp [hzero]

/-- Monotonicity of `m ↦ m * gCjs(1 / m)` for `1 ≤ m ≤ D`. -/
lemma uniform_gCjs_mono {m D r : ℕ} {lam mu : ℝ}
    (hm : 0 < m) (hmD : m ≤ D) (hlam : 0 < lam) (hlt : lam < mu) (hr : 2 ≤ r) :
    (m : ℝ) * gCjs lam r mu (1 / (m : ℝ)) ≤ (D : ℝ) * gCjs lam r mu (1 / (D : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmD)
  have hmD_R : (m : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hmD
  have hrR : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hden_m : 0 < (mu - lam) * (m : ℝ) + (r : ℝ) * lam := by nlinarith
  have hden_D : 0 < (mu - lam) * (D : ℝ) + (r : ℝ) * lam := by nlinarith
  have hm_eq : (m : ℝ) * gCjs lam r mu (1 / (m : ℝ)) =
      lam * ((mu + (r : ℝ) - 1 - lam) * (m : ℝ) + lam) / ((mu - lam) * (m : ℝ) + (r : ℝ) * lam) := by
    dsimp only [gCjs]
    have h1 : mu - lam + (r : ℝ) * lam * (1 / (m : ℝ)) ≠ 0 := by
      have : mu - lam + (r : ℝ) * lam * (1 / (m : ℝ)) = ((mu - lam) * (m : ℝ) + (r : ℝ) * lam) / (m : ℝ) := by
        field_simp [ne_of_gt hmR]
      rw [this]; exact div_ne_zero (ne_of_gt hden_m) (ne_of_gt hmR)
    field_simp [ne_of_gt hmR, h1, ne_of_gt hden_m]
  have hD_eq : (D : ℝ) * gCjs lam r mu (1 / (D : ℝ)) =
      lam * ((mu + (r : ℝ) - 1 - lam) * (D : ℝ) + lam) / ((mu - lam) * (D : ℝ) + (r : ℝ) * lam) := by
    dsimp only [gCjs]
    have h1 : mu - lam + (r : ℝ) * lam * (1 / (D : ℝ)) ≠ 0 := by
      have : mu - lam + (r : ℝ) * lam * (1 / (D : ℝ)) = ((mu - lam) * (D : ℝ) + (r : ℝ) * lam) / (D : ℝ) := by
        field_simp [ne_of_gt hDR]
      rw [this]; exact div_ne_zero (ne_of_gt hden_D) (ne_of_gt hDR)
    field_simp [ne_of_gt hDR, h1, ne_of_gt hden_D]
  rw [hm_eq, hD_eq, div_le_div_iff₀ hden_m hden_D]
  have hdiff :
      lam * ((mu + (r : ℝ) - 1 - lam) * (D : ℝ) + lam) * ((mu - lam) * (m : ℝ) + (r : ℝ) * lam) -
      lam * ((mu + (r : ℝ) - 1 - lam) * (m : ℝ) + lam) * ((mu - lam) * (D : ℝ) + (r : ℝ) * lam) =
      lam ^ 2 * ((r : ℝ) - 1) * (mu + (r : ℝ) - lam) * ((D : ℝ) - (m : ℝ)) := by ring
  have hnonneg : 0 ≤ lam ^ 2 * ((r : ℝ) - 1) * (mu + (r : ℝ) - lam) * ((D : ℝ) - (m : ℝ)) := by
    have h1 : 0 ≤ (r : ℝ) - 1 := by linarith
    have h2 : 0 ≤ mu + (r : ℝ) - lam := by linarith
    have h3 : 0 ≤ (D : ℝ) - (m : ℝ) := by linarith
    positivity
  linarith

/-- Strict margin `λ w < gCjs(λ, r, μ; w)` for all `w ∈ (0, 1)` when `0 < λ < μ ≤ 1`, `r ≥ 2`. -/
lemma lam_mul_lt_gCjs {lam mu w : ℝ} {r : ℕ}
    (hlam : 0 < lam) (hlt : lam < mu) (hmu : mu ≤ 1) (hr : 2 ≤ r) (hw0 : 0 < w) (hw1 : w < 1) :
    lam * w < gCjs lam r mu w := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hden : 0 < mu - lam + (r : ℝ) * lam * w := by
    have : 0 < (r : ℝ) * lam * w := by positivity
    linarith
  dsimp only [gCjs]
  rw [lt_div_iff₀ hden]
  have hdiff :
      lam * w * (mu + (r : ℝ) - 1 - lam + lam * w) - lam * w * (mu - lam + (r : ℝ) * lam * w) =
      lam * w * ((r : ℝ) - 1) * (1 - lam * w) := by ring
  have h1 : 0 < 1 - lam * w := by nlinarith
  have h2 : 0 < (r : ℝ) - 1 := by linarith
  have hpos : 0 < lam * w * ((r : ℝ) - 1) * (1 - lam * w) := by positivity
  linarith

/-- Elementary Householder reflection: for any unit vector `v ∈ ℝ^{r+1}`, there exists an orthogonal
matrix `Q` (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`) whose column `0` equals `v`. -/
lemma exists_orth_matrix_first_col {r : ℕ} (v : Fin (r + 1) → ℝ)
    (hv : ∑ j : Fin (r + 1), (v j) ^ 2 = 1) :
    ∃ Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      Qᵀ * Q = 1 ∧ (∀ j : Fin (r + 1), Q j 0 = v j) := by
  -- Helper when v 0 ≤ 0: Householder reflector H = I - u uᵀ / (1 - v 0) with u = v - e₀
  have hcase : ∀ v' : Fin (r + 1) → ℝ, (∑ j, (v' j) ^ 2 = 1) → v' 0 ≤ 0 →
      ∃ Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
        Qᵀ * Q = 1 ∧ (∀ j, Q j 0 = v' j) := by
    intro v' hv' hv0
    let u : Fin (r + 1) → ℝ := fun j => v' j - if j = 0 then 1 else 0
    have hd_pos : 0 < 1 - v' 0 := by linarith
    have hu_sq : ∑ j : Fin (r + 1), (u j) ^ 2 = 2 * (1 - v' 0) := by
      have hexp : ∀ j : Fin (r + 1), (u j) ^ 2 =
          (v' j) ^ 2 - 2 * (if j = 0 then v' 0 else 0) + (if j = 0 then 1 else 0) := by
        intro j; dsimp [u]; split_ifs with hj
        · subst hj; ring
        · ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [hv']
      ring
    let Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      fun j k => (if j = k then 1 else 0) - u j * u k / (1 - v' 0)
    refine ⟨Q, ?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      dsimp only [Q]
      have hne : 1 - v' 0 ≠ 0 := ne_of_gt hd_pos
      have hterm : ∀ j : Fin (r + 1),
          ((if j = a then (1 : ℝ) else 0) - u j * u a / (1 - v' 0)) *
          ((if j = b then (1 : ℝ) else 0) - u j * u b / (1 - v' 0)) =
          (if j = a then (if j = b then (1 : ℝ) else 0) else 0) -
          (if j = a then u a * u b / (1 - v' 0) else 0) -
          (if j = b then u a * u b / (1 - v' 0) else 0) +
          (u j) ^ 2 * (u a * u b / (1 - v' 0) ^ 2) := by
        intro j
        by_cases hja : j = a <;> by_cases hjb : j = b
        · subst hja; subst hjb; simp; field_simp [hne]; try ring
        · subst hja; simp [hjb]; field_simp [hne]; try ring
        · subst hjb; simp [hja]; field_simp [hne]; try ring
        · simp [hja, hjb]; field_simp [hne]; try ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hu_sq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      field_simp [hne]
      try ring
    · intro j
      dsimp only [Q, u]
      have hne : 1 - v' 0 ≠ 0 := ne_of_gt hd_pos
      by_cases hj : j = 0
      · subst hj; simp; field_simp [hne]; ring
      · simp [hj]; field_simp [hne]; ring
  by_cases h0 : v 0 ≤ 0
  · exact hcase v hv h0
  · push Not at h0
    have hneg_sq : ∑ j : Fin (r + 1), (-v j) ^ 2 = 1 := by simpa using hv
    obtain ⟨Q, hQorth, hQcol⟩ := hcase (fun j => -v j) hneg_sq (by linarith)
    refine ⟨-Q, ?_, ?_⟩
    · rw [Matrix.transpose_neg, neg_mul_neg]; exact hQorth
    · intro j; simp [hQcol j]

/-- Trace identity for any weighted frame: `∑_i w_i ‖a_i‖² = r`. -/
lemma sum_row_norm_sq_of_isWeightedFrame {m r : ℕ} {a : Fin m → Fin r → ℝ} {w : Fin m → ℝ}
    (hframe : IsWeightedFrame m r a w) :
    ∑ i : Fin m, w i * (∑ j : Fin r, (a i j) ^ 2) = (r : ℝ) := by
  have hcol : ∀ k : Fin r, ∑ i : Fin m, w i * (a i k) ^ 2 = 1 := by
    intro k
    have hx := hframe.2.2 (Pi.single k 1)
    have hlhs : ∑ i : Fin m, w i * (∑ j : Fin r, a i j * (Pi.single k (1 : ℝ) : Fin r → ℝ) j) ^ 2 =
        ∑ i : Fin m, w i * (a i k) ^ 2 := by
      congr 1; ext i; congr 2; simp [Pi.single_apply]
    have hrhs : ∑ j : Fin r, ((Pi.single k (1 : ℝ) : Fin r → ℝ) j) ^ 2 = 1 := by
      simp [Pi.single_apply]
    linarith
  calc
    ∑ i : Fin m, w i * (∑ j : Fin r, (a i j) ^ 2)
        = ∑ i : Fin m, ∑ j : Fin r, w i * (a i j) ^ 2 := by
          congr 1; ext i; rw [Finset.mul_sum]
    _ = ∑ j : Fin r, ∑ i : Fin m, w i * (a i j) ^ 2 := Finset.sum_comm
    _ = ∑ _j : Fin r, (1 : ℝ) := by congr 1; ext j; exact hcol j
    _ = (r : ℝ) := by simp

/-- Row squared norm bound in any weighted frame: `w_i ‖a_i‖² ≤ 1`. -/
lemma row_norm_sq_le_one {m r : ℕ} {a : Fin m → Fin r → ℝ} {w : Fin m → ℝ}
    (hframe : IsWeightedFrame m r a w) (i₀ : Fin m) :
    w i₀ * (∑ j : Fin r, (a i₀ j) ^ 2) ≤ 1 := by
  by_cases hz : ∑ j : Fin r, (a i₀ j) ^ 2 = 0
  · simp [hz]
  · have hpos : 0 < ∑ j : Fin r, (a i₀ j) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hz)
    have hx := hframe.2.2 (a i₀)
    have hle : w i₀ * (∑ j : Fin r, a i₀ j * a i₀ j) ^ 2 ≤
        ∑ i : Fin m, w i * (∑ j : Fin r, a i j * a i₀ j) ^ 2 :=
      Finset.single_le_sum (f := fun i => w i * (∑ j : Fin r, a i j * a i₀ j) ^ 2)
        (fun i _ => mul_nonneg (le_of_lt (hframe.1 i)) (sq_nonneg _))
        (Finset.mem_univ i₀)
    rw [hx] at hle
    have hsq : ∑ j : Fin r, a i₀ j * a i₀ j = ∑ j : Fin r, (a i₀ j) ^ 2 := by
      congr 1; ext j; ring
    rw [hsq] at hle
    nlinarith

/-- **Core Lemma (Weighted Large-Row Schur-Complement Cauchy–Schwarz Reduction):**
Given an `m`-row rank-`(r+1)` weighted frame (`r ≥ 1`, `m > r + 1`), if row `i₀` satisfies
`t₀ := w i₀ ‖a i₀‖² ≥ gCjs λ (r+1) μ_prev (w i₀)` with `0 < λ < μ_prev ≤ 1`,
and `GtzWeightedAt (m - 1) r μ_prev` holds, then there exists an `(r+1)`-subset `I` containing `i₀`
whose unweighted Gram matrix dominates `λ • I_{r+1}`. -/
lemma large_row_schur_reduction {m r : ℕ} {lam mu_prev : ℝ}
    (hr : 1 ≤ r) (hm : r + 1 < m)
    (hlam : 0 < lam) (hlt : lam < mu_prev) (hmu : mu_prev ≤ 1)
    (hprev : GtzWeightedAt (m - 1) r mu_prev)
    (a : Fin m → Fin (r + 1) → ℝ) (w : Fin m → ℝ)
    (hframe : IsWeightedFrame m (r + 1) a w) (hw_sum_eq : ∑ i, w i = 1)
    (i₀ : Fin m)
    (hrow : gCjs lam (r + 1) mu_prev (w i₀) ≤ w i₀ * (∑ j : Fin (r + 1), (a i₀ j) ^ 2)) :
    ∃ I : Finset (Fin m), I.card = r + 1 ∧
      ∀ x : Fin (r + 1) → ℝ, lam * (∑ j, (x j) ^ 2) ≤ ∑ i ∈ I, (∑ j, a i j * x j) ^ 2 := by
  classical
  have hrR : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hrp1 : 2 ≤ r + 1 := by omega
  have hwi0_pos : 0 < w i₀ := hframe.1 i₀
  have hwi0_lt1 : w i₀ < 1 := by
    have hother : ∃ j : Fin m, j ≠ i₀ := by
      have hm2 : 2 ≤ m := by omega
      by_cases h0 : i₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by intro heq; rw [h0] at heq; exact absurd (congrArg Fin.val heq) (by norm_num)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨j, hjne⟩ := hother
    have hpair : w i₀ + w j ≤ ∑ k : Fin m, w k := by
      have hsub : ({i₀, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => le_of_lt (hframe.1 k))
      rwa [Finset.sum_pair hjne.symm] at hs
    linarith [hframe.1 j, hw_sum_eq]
  set t₀ : ℝ := w i₀ * (∑ j : Fin (r + 1), (a i₀ j) ^ 2)
  have ht0_gt : lam * w i₀ < t₀ :=
    lt_of_lt_of_le (lam_mul_lt_gCjs hlam hlt hmu hrp1 hwi0_pos hwi0_lt1) hrow
  have ht0_pos : 0 < t₀ := lt_trans (mul_pos hlam hwi0_pos) ht0_gt
  have ht0_le1 : t₀ ≤ 1 := row_norm_sq_le_one hframe i₀
  set αsq : ℝ := ∑ j : Fin (r + 1), (a i₀ j) ^ 2
  have hαsq_eq : αsq = t₀ / w i₀ := by
    dsimp only [t₀, αsq]; field_simp [ne_of_gt hwi0_pos]
  have hαsq_pos : 0 < αsq := by rw [hαsq_eq]; exact div_pos ht0_pos hwi0_pos
  have hΔ_pos : 0 < αsq - lam := by
    rw [hαsq_eq, sub_pos, lt_div_iff₀ hwi0_pos]; exact ht0_gt
  -- Rotate coordinates via Householder orthogonal matrix Q so a i₀ lies along e₀
  let v₀ : Fin (r + 1) → ℝ := fun j => a i₀ j / Real.sqrt αsq
  have hv0_norm : ∑ j : Fin (r + 1), (v₀ j) ^ 2 = 1 := by
    dsimp only [v₀]
    simp_rw [div_pow, Real.sq_sqrt (le_of_lt hαsq_pos), ← Finset.sum_div]
    exact div_self (ne_of_gt hαsq_pos)
  obtain ⟨Q, hQorth, hQcol0⟩ := exists_orth_matrix_first_col v₀ hv0_norm
  -- Qᵀ * Q = 1 implies Q is orthogonal (also Q * Qᵀ = 1)
  have hQmul : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQorth
  have hQ_pres : ∀ y : Fin (r + 1) → ℝ,
      ∑ j, (Q.mulVec y j) ^ 2 = ∑ j, (y j) ^ 2 :=
    (isOrthonormalCols_iff_sum_sq Q).mp hQorth
  -- Rotated atoms: b i k = ∑ j, Q j k * a i j = (Qᵀ *ᵥ a i) k
  let b : Fin m → Fin (r + 1) → ℝ := fun i k => ∑ j : Fin (r + 1), Q j k * a i j
  have hb_dot : ∀ (i : Fin m) (y : Fin (r + 1) → ℝ),
      ∑ k : Fin (r + 1), b i k * y k = ∑ j : Fin (r + 1), a i j * (Q.mulVec y j) := by
    intro i y
    calc
      ∑ k : Fin (r + 1), (∑ j : Fin (r + 1), Q j k * a i j) * y k
          = ∑ k : Fin (r + 1), ∑ j : Fin (r + 1), a i j * (Q j k * y k) := by
            congr 1; ext k; rw [Finset.sum_mul]; congr 1; ext j; ring
      _ = ∑ j : Fin (r + 1), ∑ k : Fin (r + 1), a i j * (Q j k * y k) := Finset.sum_comm
      _ = ∑ j : Fin (r + 1), a i j * (Q.mulVec y j) := by
            congr 1; ext j; rw [← Finset.mul_sum]; rfl
  have hb_frame : IsWeightedFrame m (r + 1) b w := by
    refine ⟨hframe.1, hframe.2.1, ?_⟩
    intro y
    simp_rw [hb_dot]
    rw [hframe.2.2 (Q.mulVec y), hQ_pres y]
  -- Check b i₀ 0 = √αsq and b i₀ (succ k) = 0!
  have hb0_0 : b i₀ 0 = Real.sqrt αsq := by
    dsimp only [b]
    have : ∑ j : Fin (r + 1), Q j 0 * a i₀ j = ∑ j : Fin (r + 1), (a i₀ j) ^ 2 / Real.sqrt αsq := by
      congr 1; ext j; rw [hQcol0 j]; dsimp [v₀]; ring
    rw [this, ← Finset.sum_div, Real.div_sqrt]
  have hb0_tail : ∀ k : Fin r, b i₀ k.succ = 0 := by
    intro k
    dsimp only [b]
    have hq : ∑ j : Fin (r + 1), Q j k.succ * Q j 0 = 0 := by
      have h := congr_fun (congr_fun hQorth k.succ) 0
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_ne_zero] using h
    calc
      ∑ j : Fin (r + 1), Q j k.succ * a i₀ j
          = Real.sqrt αsq * ∑ j : Fin (r + 1), Q j k.succ * Q j 0 := by
            rw [Finset.mul_sum]; congr 1; ext j
            rw [hQcol0 j]; dsimp [v₀]
            have hne : Real.sqrt αsq ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαsq_pos)
            field_simp [hne]
      _ = 0 := by rw [hq, mul_zero]
  -- Reindex the m - 1 remaining indices (univ.erase i₀) via Fin (m - 1)
  let rem : Finset (Fin m) := Finset.univ.erase i₀
  have hrem_card : rem.card = m - 1 := by simp [rem]
  let eqv : Fin (m - 1) ≃ rem := (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
  let ι : Fin (m - 1) ↪ Fin m := ⟨fun p => (eqv p).1, fun p₁ p₂ h => eqv.injective (Subtype.ext h)⟩
  have hι_ne : ∀ p : Fin (m - 1), ι p ≠ i₀ := fun p => (Finset.mem_erase.mp (eqv p).2).1
  -- Define c_p = b (ι p) 0, y_p k = b (ι p) k.succ, and Schur-complement weights w_schur
  let c : Fin (m - 1) → ℝ := fun p => b (ι p) 0
  let ymat : Fin (m - 1) → Fin r → ℝ := fun p k => b (ι p) k.succ
  let θ : Fin (m - 1) → ℝ := fun p => (αsq - lam) / (αsq - lam + (r : ℝ) * (c p) ^ 2)
  have hθ_pos : ∀ p, 0 < θ p := fun p => div_pos hΔ_pos (by positivity)
  let w_schur : Fin (m - 1) → ℝ := fun p => (lam / mu_prev) * w (ι p) / θ p
  let a_schur : Fin (m - 1) → Fin r → ℝ := fun p k => Real.sqrt (mu_prev / lam * θ p) * ymat p k
  -- Sum identity: ∑_p w(ι p) c_p^2 = 1 - t₀
  have hsum_wc2 : ∑ p : Fin (m - 1), w (ι p) * (c p) ^ 2 = 1 - t₀ := by
    have h0 := hb_frame.2.2 (Pi.single 0 1)
    have hlhs : ∑ i : Fin m, w i * (b i 0) ^ 2 = 1 := by
      have h1 : ∀ i : Fin m, ∑ k : Fin (r + 1), b i k * (Pi.single 0 (1 : ℝ) : Fin (r + 1) → ℝ) k = b i 0 := by
        intro i; simp [Pi.single_apply]
      have h2 : ∑ k : Fin (r + 1), ((Pi.single 0 (1 : ℝ) : Fin (r + 1) → ℝ) k) ^ 2 = 1 := by
        simp [Pi.single_apply]
      simpa [h1, h2] using h0
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => w i * (b i 0) ^ 2) (Finset.mem_univ i₀)
    have hrem_eq : ∑ p : Fin (m - 1), w (ι p) * (c p) ^ 2 = ∑ i ∈ rem, w i * (b i 0) ^ 2 := by
      rw [← Finset.sum_coe_sort rem (fun i => w i * (b i 0) ^ 2)]
      exact Equiv.sum_comp eqv (fun i : rem => w i.1 * (b i.1 0) ^ 2)
    have hi0_term : w i₀ * (b i₀ 0) ^ 2 = t₀ := by
      rw [hb0_0, Real.sq_sqrt (le_of_lt hαsq_pos)]
    linarith
  have hsum_wrem : ∑ p : Fin (m - 1), w (ι p) = 1 - w i₀ := by
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
    have hrem_eq : ∑ p : Fin (m - 1), w (ι p) = ∑ i ∈ rem, w i := by
      rw [← Finset.sum_coe_sort rem w]
      exact Equiv.sum_comp eqv (fun i : rem => w i.1)
    linarith
  -- Check ∑ w_schur p ≤ 1 from hrow : gCjs lam (r+1) mu_prev (w i₀) ≤ t₀!
  have hw_schur_sum : ∑ p : Fin (m - 1), w_schur p ≤ 1 := by
    have hexp : ∀ p : Fin (m - 1), w_schur p =
        (lam / mu_prev) * w (ι p) + (lam / mu_prev) * ((r : ℝ) / (αsq - lam)) * (w (ι p) * (c p) ^ 2) := by
      intro p
      dsimp only [w_schur, θ]
      have hne : αsq - lam ≠ 0 := ne_of_gt hΔ_pos
      have hne2 : mu_prev ≠ 0 := ne_of_gt (lt_trans hlam hlt)
      field_simp [hne, hne2]
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_wrem, hsum_wc2]
    have hmu_pos : 0 < mu_prev := lt_trans hlam hlt
    have hden_g : 0 < mu_prev - lam + ((r + 1 : ℕ) : ℝ) * lam * w i₀ := by
      have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [this]
      have hpos : 0 < ((r : ℝ) + 1) * lam * w i₀ := by positivity
      linarith
    have hg_mul : lam * w i₀ * (mu_prev + ((r + 1 : ℕ) : ℝ) - 1 - lam + lam * w i₀) ≤
        t₀ * (mu_prev - lam + ((r + 1 : ℕ) : ℝ) * lam * w i₀) := by
      dsimp only [gCjs] at hrow
      exact (div_le_iff₀ hden_g).mp hrow
    have hden_sub : 0 < t₀ - lam * w i₀ := sub_pos.mpr ht0_gt
    -- Rewrite LHS using αsq - lam = (t₀ - lam * w i₀) / w i₀
    have hlhs_eq :
        (lam / mu_prev) * (1 - w i₀) + (lam / mu_prev) * ((r : ℝ) / (αsq - lam)) * (1 - t₀) =
        (lam * (1 - w i₀) * (t₀ - lam * w i₀) + (r : ℝ) * lam * w i₀ * (1 - t₀)) /
          (mu_prev * (t₀ - lam * w i₀)) := by
      rw [hαsq_eq]
      have hne1 : t₀ - lam * w i₀ ≠ 0 := ne_of_gt hden_sub
      have hne2 : w i₀ ≠ 0 := ne_of_gt hwi0_pos
      have hne3 : mu_prev ≠ 0 := ne_of_gt hmu_pos
      have hne4 : t₀ / w i₀ - lam ≠ 0 := by
        have : t₀ / w i₀ - lam = (t₀ - lam * w i₀) / w i₀ := by field_simp [hne2]
        rw [this]; exact div_ne_zero hne1 hne2
      field_simp [hne1, hne2, hne3, hne4]
    rw [hlhs_eq, div_le_one (mul_pos hmu_pos hden_sub)]
    have hrp1_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hrp1_cast] at hg_mul
    linarith
  -- Check (a_schur, w_schur) is a valid rank-r weighted frame!
  have ha_schur_frame : IsWeightedFrame (m - 1) r a_schur w_schur := by
    refine ⟨fun p => div_pos (mul_pos (div_pos hlam (lt_trans hlam hlt)) (hframe.1 (ι p))) (hθ_pos p),
      hw_schur_sum, ?_⟩
    intro z
    -- Embed z : Fin r → ℝ into z_ext = (0, z) : Fin (r + 1) → ℝ
    let z_ext : Fin (r + 1) → ℝ := Fin.cons 0 z
    have hz_frame := hb_frame.2.2 z_ext
    have hterm_eq : ∀ p : Fin (m - 1),
        w_schur p * (∑ k : Fin r, a_schur p k * z k) ^ 2 = w (ι p) * (∑ k : Fin (r + 1), b (ι p) k * z_ext k) ^ 2 := by
      intro p
      have hdot : ∑ k : Fin (r + 1), b (ι p) k * z_ext k = ∑ k : Fin r, ymat p k * z k := by
        rw [Fin.sum_univ_succ]; simp [z_ext, ymat]
      have ha_dot : ∑ k : Fin r, a_schur p k * z k =
          Real.sqrt (mu_prev / lam * θ p) * ∑ k : Fin r, ymat p k * z k := by
        dsimp only [a_schur]; rw [Finset.mul_sum]; congr 1; ext k; ring
      rw [hdot, ha_dot, mul_pow]
      have hrad : 0 ≤ mu_prev / lam * θ p := le_of_lt (mul_pos (div_pos (lt_trans hlam hlt) hlam) (hθ_pos p))
      rw [Real.sq_sqrt hrad]
      dsimp only [w_schur]
      have hne1 : lam ≠ 0 := ne_of_gt hlam
      have hne2 : mu_prev ≠ 0 := ne_of_gt (lt_trans hlam hlt)
      have hne3 : θ p ≠ 0 := ne_of_gt (hθ_pos p)
      field_simp [hne1, hne2, hne3]
    simp_rw [hterm_eq]
    have hsum_rem : ∑ p : Fin (m - 1), w (ι p) * (∑ k : Fin (r + 1), b (ι p) k * z_ext k) ^ 2 =
        ∑ i ∈ rem, w i * (∑ k : Fin (r + 1), b i k * z_ext k) ^ 2 := by
      rw [← Finset.sum_coe_sort rem (fun i => w i * (∑ k : Fin (r + 1), b i k * z_ext k) ^ 2)]
      exact Equiv.sum_comp eqv (fun i : rem => w i.1 * (∑ k : Fin (r + 1), b i.1 k * z_ext k) ^ 2)
    rw [hsum_rem]
    have hi0_zero : w i₀ * (∑ k : Fin (r + 1), b i₀ k * z_ext k) ^ 2 = 0 := by
      have : ∑ k : Fin (r + 1), b i₀ k * z_ext k = 0 := by
        rw [Fin.sum_univ_succ]; simp [z_ext, hb0_tail]
      simp [this]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i => w i * (∑ k : Fin (r + 1), b i k * z_ext k) ^ 2) (Finset.mem_univ i₀)
    have hnorm_ext : ∑ k : Fin (r + 1), (z_ext k) ^ 2 = ∑ k : Fin r, (z k) ^ 2 := by
      rw [Fin.sum_univ_succ]; simp [z_ext]
    linarith
  -- Apply inductive hypothesis `hprev` on `(a_schur, w_schur)`!
  obtain ⟨J, hJcard, hJbound⟩ := hprev a_schur w_schur ha_schur_frame
  -- Map J back to I' = J.map ι ⊆ rem, and set I = insert i₀ I'
  let I' : Finset (Fin m) := J.map ι
  have hi0_not_I' : i₀ ∉ I' := by
    simp only [I', Finset.mem_map]; rintro ⟨p, _, hp⟩; exact hι_ne p hp
  let I : Finset (Fin m) := insert i₀ I'
  have hI_card : I.card = r + 1 := by
    rw [Finset.card_insert_of_notMem hi0_not_I', Finset.card_map, hJcard]
  refine ⟨I, hI_card, ?_⟩
  -- For any x : Fin (r+1) → ℝ, rotate y = Qᵀ *ᵥ x so ∑_j a_i j x_j = ∑_k b_i k y_k and ‖y‖² = ‖x‖²!
  intro x
  let y : Fin (r + 1) → ℝ := Qᵀ.mulVec x
  have hQy : Q.mulVec y = x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, hQmul, Matrix.one_mulVec]
  have hy_norm : ∑ k : Fin (r + 1), (y k) ^ 2 = ∑ j : Fin (r + 1), (x j) ^ 2 := by
    rw [← hQ_pres y, hQy]
  have hax_eq : ∀ i : Fin m, ∑ j : Fin (r + 1), a i j * x j = ∑ k : Fin (r + 1), b i k * y k := by
    intro i; rw [hb_dot i y, hQy]
  simp_rw [hax_eq, ← hy_norm]
  -- Split y into y₀ = y 0 and z = fun k => y k.succ
  let y₀ : ℝ := y 0
  let z : Fin r → ℝ := fun k => y k.succ
  have hy_split : ∑ k : Fin (r + 1), (y k) ^ 2 = y₀ ^ 2 + ∑ k : Fin r, (z k) ^ 2 := by
    rw [Fin.sum_univ_succ]
  rw [hy_split]
  -- Expand ∑_{i ∈ I} (b_i · y)^2 = αsq * y₀^2 + ∑_{p ∈ J} (c_p y₀ + ymat_p · z)^2
  let yz : Fin (m - 1) → ℝ := fun p => ∑ k : Fin r, ymat p k * z k
  have hI_sum : ∑ i ∈ I, (∑ k : Fin (r + 1), b i k * y k) ^ 2 =
      αsq * y₀ ^ 2 + ∑ p ∈ J, (c p * y₀ + yz p) ^ 2 := by
    rw [Finset.sum_insert hi0_not_I']
    have h0_term : (∑ k : Fin (r + 1), b i₀ k * y k) ^ 2 = αsq * y₀ ^ 2 := by
      have : ∑ k : Fin (r + 1), b i₀ k * y k = Real.sqrt αsq * y₀ := by
        rw [Fin.sum_univ_succ]; simp [hb0_0, hb0_tail, y₀]
      rw [this, mul_pow, Real.sq_sqrt (le_of_lt hαsq_pos)]
    rw [h0_term]
    congr 1
    simp only [I', Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    rw [Fin.sum_univ_succ]
  rw [hI_sum]
  -- From hJbound z: lam * ∑ (z k)^2 ≤ ∑_{p ∈ J} θ p * (yz p)^2
  have hJ_θ : lam * ∑ k : Fin r, (z k) ^ 2 ≤ ∑ p ∈ J, θ p * (yz p) ^ 2 := by
    have h1 := hJbound z
    have hsum_eq : ∑ p ∈ J, (∑ k : Fin r, a_schur p k * z k) ^ 2 =
        (mu_prev / lam) * ∑ p ∈ J, θ p * (yz p) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      have ha_dot : ∑ k : Fin r, a_schur p k * z k = Real.sqrt (mu_prev / lam * θ p) * yz p := by
        dsimp only [a_schur, yz]; rw [Finset.mul_sum]; congr 1; ext k; ring
      rw [ha_dot, mul_pow, Real.sq_sqrt (le_of_lt (mul_pos (div_pos (lt_trans hlam hlt) hlam) (hθ_pos p)))]
      ring
    rw [hsum_eq] at h1
    have hmu_pos : 0 < mu_prev := lt_trans hlam hlt
    have hmul : lam * (mu_prev * ∑ k : Fin r, (z k) ^ 2) ≤
        lam * ((mu_prev / lam) * ∑ p ∈ J, θ p * (yz p) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hlam)
    have hrhs_simp : lam * ((mu_prev / lam) * ∑ p ∈ J, θ p * (yz p) ^ 2) =
        mu_prev * ∑ p ∈ J, θ p * (yz p) ^ 2 := by
      field_simp [ne_of_gt hlam]
    rw [hrhs_simp] at hmul
    nlinarith
  -- Now the exact Schur-complement + Cauchy-Schwarz step!
  -- Let D = (αsq - lam) + ∑_{p ∈ J} c_p^2 > 0, s_p = c_p^2 + (αsq - lam)/r > 0 (so ∑_{p ∈ J} s_p = D!)
  let D : ℝ := (αsq - lam) + ∑ p ∈ J, (c p) ^ 2
  have hD_pos : 0 < D := by
    have : 0 ≤ ∑ p ∈ J, (c p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    linarith
  let s : Fin (m - 1) → ℝ := fun p => (c p) ^ 2 + (αsq - lam) / (r : ℝ)
  have hs_pos : ∀ p, 0 < s p := fun p => by positivity
  have hs_sum : ∑ p ∈ J, s p = D := by
    dsimp only [s, D]
    rw [Finset.sum_add_distrib, Finset.sum_const, hJcard, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by linarith : (r : ℝ) ≠ 0)]
    ring
  -- Cauchy-Schwarz: (∑_{p ∈ J} c_p * yz_p)^2 ≤ D * ∑_{p ∈ J} (c_p^2 / s_p) * yz_p^2
  have hcs_schur : (∑ p ∈ J, c p * yz p) ^ 2 ≤ D * ∑ p ∈ J, ((c p) ^ 2 / s p) * (yz p) ^ 2 := by
    let f : Fin (m - 1) → ℝ := fun p => Real.sqrt (s p)
    let g : Fin (m - 1) → ℝ := fun p => c p * yz p / Real.sqrt (s p)
    have hfg : ∑ p ∈ J, c p * yz p = ∑ p ∈ J, f p * g p := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [f, g]
      have hne : Real.sqrt (s p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hs_pos p))
      field_simp [hne]
    rw [hfg]
    calc
      (∑ p ∈ J, f p * g p) ^ 2
          ≤ (∑ p ∈ J, (f p) ^ 2) * (∑ p ∈ J, (g p) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq J f g
      _ = D * ∑ p ∈ J, ((c p) ^ 2 / s p) * (yz p) ^ 2 := by
          have hf2 : ∑ p ∈ J, (f p) ^ 2 = D := by
            rw [← hs_sum]; apply Finset.sum_congr rfl; intro p _; exact Real.sq_sqrt (le_of_lt (hs_pos p))
          have hg2 : ∑ p ∈ J, (g p) ^ 2 = ∑ p ∈ J, ((c p) ^ 2 / s p) * (yz p) ^ 2 := by
            apply Finset.sum_congr rfl; intro p _
            dsimp only [g]
            rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt (hs_pos p))]
            ring
          rw [hf2, hg2]
  -- Check: 1 - c_p^2 / s_p = θ p!
  have h1_sub : ∀ p ∈ J, (1 - (c p) ^ 2 / s p) * (yz p) ^ 2 = θ p * (yz p) ^ 2 := by
    intro p _
    congr 1
    dsimp only [s, θ]
    have hne1 : (r : ℝ) ≠ 0 := by linarith
    have hne2 : (c p) ^ 2 + (αsq - lam) / (r : ℝ) ≠ 0 := ne_of_gt (hs_pos p)
    have hne3 : αsq - lam + (r : ℝ) * (c p) ^ 2 ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
    ring
  -- Completing the square in y₀:
  -- αsq y₀² + ∑ (c_p y₀ + yz_p)² - lam y₀² = D * y₀² + 2 * B * y₀ + ∑ yz_p² ≥ ∑ yz_p² - B² / D ≥ ∑ θ_p yz_p²!
  let B : ℝ := ∑ p ∈ J, c p * yz p
  have hexp_sq :
      (αsq * y₀ ^ 2 + ∑ p ∈ J, (c p * y₀ + yz p) ^ 2) - lam * y₀ ^ 2 =
      D * y₀ ^ 2 + 2 * B * y₀ + ∑ p ∈ J, (yz p) ^ 2 := by
    have hJ_exp : ∑ p ∈ J, (c p * y₀ + yz p) ^ 2 =
        (∑ p ∈ J, (c p) ^ 2) * y₀ ^ 2 + 2 * B * y₀ + ∑ p ∈ J, (yz p) ^ 2 := by
      have : ∀ p : Fin (m - 1), (c p * y₀ + yz p) ^ 2 =
          (c p) ^ 2 * y₀ ^ 2 + 2 * (c p * yz p) * y₀ + (yz p) ^ 2 := fun p => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    rw [hJ_exp]; dsimp only [D]; ring
  have hcomplete : 0 ≤ D * y₀ ^ 2 + 2 * B * y₀ + B ^ 2 / D := by
    have : D * y₀ ^ 2 + 2 * B * y₀ + B ^ 2 / D = (Real.sqrt D * y₀ + B / Real.sqrt D) ^ 2 := by
      have hne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
      field_simp [hne]
      rw [Real.sq_sqrt (le_of_lt hD_pos)]
      ring
    rw [this]; exact sq_nonneg _
  have hB2_le : B ^ 2 / D ≤ ∑ p ∈ J, ((c p) ^ 2 / s p) * (yz p) ^ 2 :=
    (div_le_iff₀' hD_pos).mpr hcs_schur
  have hdiff_sum : ∑ p ∈ J, (yz p) ^ 2 - ∑ p ∈ J, ((c p) ^ 2 / s p) * (yz p) ^ 2 =
      ∑ p ∈ J, θ p * (yz p) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have := h1_sub p hp
    linarith
  linarith

/-- **Main Carathéodory–Jensen–Schur (CJS) Induction Step:**
If `GtzWeightedAt n r μ_prev` holds for all `n`, and `0 < λ < μ_prev ≤ 1`, `r ≥ 1`, and
`D * gCjs λ (r+1) μ_prev (1 / D) ≤ r + 1` where `D = (r+1)(r+2)/2`,
then `GtzWeightedAt n (r+1) λ` holds for ALL `n`! -/
theorem cjs_induction_step {r : ℕ} {lam mu_prev : ℝ}
    (hr : 1 ≤ r) (hlam : 0 < lam) (hlt : lam < mu_prev) (hmu : mu_prev ≤ 1)
    (hprev : ∀ n, GtzWeightedAt n r mu_prev)
    (hD_cond : (((r + 1) * (r + 2) / 2 : ℕ) : ℝ) *
      gCjs lam (r + 1) mu_prev (1 / (((r + 1) * (r + 2) / 2 : ℕ) : ℝ)) ≤ ((r + 1 : ℕ) : ℝ)) :
    ∀ n, GtzWeightedAt n (r + 1) lam := by
  apply gtzWeightedAt_of_le_dimSym (r := r + 1) (μ := lam)
  intro m hmD a w hframe
  have hm_ge : r + 1 ≤ m := card_ge_rank_of_isWeightedFrame hframe
  by_cases hmeq : m = r + 1
  · -- Base case m = r + 1: I = univ works directly since w_i ≤ 1 and λ ≤ 1
    refine ⟨Finset.univ, by simp [hmeq], ?_⟩
    intro x
    calc
      lam * ∑ j, (x j) ^ 2 ≤ 1 * ∑ j, (x j) ^ 2 := by
        have hnonneg : 0 ≤ ∑ j : Fin (r + 1), (x j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
        nlinarith
      _ = ∑ i : Fin m, w i * (∑ j, a i j * x j) ^ 2 := by rw [one_mul, hframe.2.2 x]
      _ ≤ ∑ i : Fin m, (∑ j, a i j * x j) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        have hwi_le : w i ≤ 1 := le_trans
          (Finset.single_le_sum (fun j _ => le_of_lt (hframe.1 j)) (Finset.mem_univ i)) hframe.2.1
        nlinarith [sq_nonneg (∑ j, a i j * x j)]
  · -- m > r + 1: normalize weights to sum to 1 (strictly strengthens the bound!)
    have hm_gt : r + 1 < m := lt_of_le_of_ne hm_ge (Ne.symm hmeq)
    have hm_pos : 0 < m := by omega
    set Wtot : ℝ := ∑ i : Fin m, w i
    have hWtot_pos : 0 < Wtot :=
      Finset.sum_pos (fun i _ => hframe.1 i) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have hWtot_le1 : Wtot ≤ 1 := hframe.2.1
    let w_norm : Fin m → ℝ := fun i => w i / Wtot
    let a_norm : Fin m → Fin (r + 1) → ℝ := fun i j => Real.sqrt Wtot * a i j
    have hw_norm_sum : ∑ i : Fin m, w_norm i = 1 := by
      dsimp only [w_norm]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hWtot_pos)
    have ha_norm_frame : IsWeightedFrame m (r + 1) a_norm w_norm := by
      refine ⟨fun i => div_pos (hframe.1 i) hWtot_pos, le_of_eq hw_norm_sum, ?_⟩
      intro x
      rw [← hframe.2.2 x]
      congr 1; ext i
      have hdot : ∑ j : Fin (r + 1), a_norm i j * x j = Real.sqrt Wtot * ∑ j : Fin (r + 1), a i j * x j := by
        dsimp only [a_norm]; rw [Finset.mul_sum]; congr 1; ext j; ring
      rw [hdot, mul_pow, Real.sq_sqrt (le_of_lt hWtot_pos)]
      dsimp only [w_norm]; field_simp [ne_of_gt hWtot_pos]
    -- By Jensen + monotonicity, ∑ gCjs(w_norm i) ≤ m * gCjs(1/m) ≤ D * gCjs(1/D) ≤ r+1 = ∑ t_i!
    have hsum_t : ∑ i : Fin m, w_norm i * (∑ j : Fin (r + 1), (a_norm i j) ^ 2) = ((r + 1 : ℕ) : ℝ) :=
      sum_row_norm_sq_of_isWeightedFrame ha_norm_frame
    have hsum_g_le : ∑ i : Fin m, gCjs lam (r + 1) mu_prev (w_norm i) ≤
        ∑ i : Fin m, w_norm i * (∑ j : Fin (r + 1), (a_norm i j) ^ 2) := by
      rw [hsum_t]
      calc
        ∑ i : Fin m, gCjs lam (r + 1) mu_prev (w_norm i)
            ≤ (m : ℝ) * gCjs lam (r + 1) mu_prev (1 / (m : ℝ)) :=
              sum_gCjs_le_uniform hm_pos hlam hlt (by omega) w_norm (fun i => le_of_lt (ha_norm_frame.1 i)) hw_norm_sum
        _ ≤ (((r + 1) * (r + 2) / 2 : ℕ) : ℝ) *
              gCjs lam (r + 1) mu_prev (1 / (((r + 1) * (r + 2) / 2 : ℕ) : ℝ)) :=
              uniform_gCjs_mono hm_pos hmD hlam hlt (by omega)
        _ ≤ ((r + 1 : ℕ) : ℝ) := hD_cond
    -- Pigeonhole: ∃ i₀ with gCjs(w_norm i₀) ≤ t_{i₀}
    have hex_i0 : ∃ i₀ : Fin m,
        gCjs lam (r + 1) mu_prev (w_norm i₀) ≤ w_norm i₀ * (∑ j : Fin (r + 1), (a_norm i₀ j) ^ 2) := by
      by_contra hno
      push Not at hno
      have hlt_sum : ∑ i : Fin m, w_norm i * (∑ j : Fin (r + 1), (a_norm i j) ^ 2) <
          ∑ i : Fin m, gCjs lam (r + 1) mu_prev (w_norm i) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i _ => hno i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i0
    obtain ⟨I, hIcard, hIbound⟩ :=
      large_row_schur_reduction hr hm_gt hlam hlt hmu (hprev (m - 1)) a_norm w_norm ha_norm_frame hw_norm_sum i₀ hi₀
    refine ⟨I, hIcard, ?_⟩
    intro x
    have h1 := hIbound x
    have hscale : ∑ i ∈ I, (∑ j : Fin (r + 1), a_norm i j * x j) ^ 2 =
        Wtot * ∑ i ∈ I, (∑ j : Fin (r + 1), a i j * x j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hdot : ∑ j : Fin (r + 1), a_norm i j * x j = Real.sqrt Wtot * ∑ j : Fin (r + 1), a i j * x j := by
        dsimp only [a_norm]; rw [Finset.mul_sum]; congr 1; ext j; ring
      rw [hdot, mul_pow, Real.sq_sqrt (le_of_lt hWtot_pos)]
    rw [hscale] at h1
    have hnonneg : 0 ≤ ∑ i ∈ I, (∑ j : Fin (r + 1), a i j * x j) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith

/-- **MAIN THEOREM 1 (Rank 3 Weighted CJS Bound — Exact Algebraic Constant):**
For ALL `n`, every rank-3 real weighted frame admits a 3-subset with squared least singular value
`≥ (27 - 3√41) / 10 ≈ 0.77906273` (inverse spectral norm `≤ √((9 + √41)/12) ≈ 1.13295794`). -/
theorem gtzWeightedAt_three_cjs (n : ℕ) :
    GtzWeightedAt n 3 ((27 - 3 * Real.sqrt 41) / 10) := by
  have hsq41 : (Real.sqrt 41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have h41_gt : (6 : ℝ) < Real.sqrt 41 := by
    have : (6 : ℝ) = Real.sqrt 36 := by norm_num
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h41_lt : Real.sqrt 41 < (7 : ℝ) := by
    have : (7 : ℝ) = Real.sqrt 49 := by norm_num
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_pos : 0 < (27 - 3 * Real.sqrt 41) / 10 := by linarith
  have hlam_lt1 : (27 - 3 * Real.sqrt 41) / 10 < 1 := by linarith
  apply cjs_induction_step (r := 2) (lam := (27 - 3 * Real.sqrt 41) / 10) (mu_prev := 1)
    (by norm_num) hlam_pos hlam_lt1 le_rfl gtzWeightedAt_two
  -- Verify 6 * gCjs lam 3 1 (1/6) = 3!
  have hD : (2 + 1) * (2 + 2) / 2 = 6 := by norm_num
  rw [hD]
  dsimp only [gCjs]
  push_cast
  have hden_pos :
      (0 : ℝ) < 1 - (27 - 3 * Real.sqrt 41) / 10 +
        (3 : ℝ) * ((27 - 3 * Real.sqrt 41) / 10) * (1 / (6 : ℝ)) := by
    linarith
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  nlinarith [hsq41]

/-- **MAIN THEOREM 2 (Rank 4 Weighted CJS Bound, `μ₄ = 54807/100000`, `C₄ ≤ 1.35078`):** -/
theorem gtzWeightedAt_four_cjs (n : ℕ) :
    GtzWeightedAt n 4 (54807 / 100000 : ℝ) := by
  have h3 : ∀ m, GtzWeightedAt m 3 (77906 / 100000 : ℝ) := by
    intro m a w hf
    obtain ⟨I, hIc, hIb⟩ := gtzWeightedAt_three_cjs m a w hf
    refine ⟨I, hIc, fun x => le_trans ?_ (hIb x)⟩
    have h41_lt : Real.sqrt 41 < (96047 / 15000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hle : (77906 / 100000 : ℝ) ≤ (27 - 3 * Real.sqrt 41) / 10 := by linarith
    exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun j _ => sq_nonneg _)
  apply cjs_induction_step (r := 3) (lam := 54807 / 100000) (mu_prev := 77906 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
  have hD : (3 + 1) * (3 + 2) / 2 = 10 := by norm_num
  rw [hD]; dsimp only [gCjs]; norm_num

/-- **MAIN THEOREM 3 (Rank 5 Weighted CJS Bound, `μ₅ = 36333/100000`, `C₅ ≤ 1.65902`):** -/
theorem gtzWeightedAt_five_cjs (n : ℕ) :
    GtzWeightedAt n 5 (36333 / 100000 : ℝ) := by
  apply cjs_induction_step (r := 4) (lam := 36333 / 100000) (mu_prev := 54807 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) gtzWeightedAt_four_cjs
  have hD : (4 + 1) * (4 + 2) / 2 = 15 := by norm_num
  rw [hD]; dsimp only [gCjs]; norm_num

/-- **MAIN THEOREM 4 (Rank 6 Weighted CJS Bound, `μ₆ = 23120/100000`, `C₆ ≤ 2.07973`):** -/
theorem gtzWeightedAt_six_cjs (n : ℕ) :
    GtzWeightedAt n 6 (23120 / 100000 : ℝ) := by
  apply cjs_induction_step (r := 5) (lam := 23120 / 100000) (mu_prev := 36333 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) gtzWeightedAt_five_cjs
  have hD : (5 + 1) * (5 + 2) / 2 = 21 := by norm_num
  rw [hD]; dsimp only [gCjs]; norm_num

/-- **UNWEIGHTED COROLLARY FOR ALL `n ≥ 3`, RANK 3:**
Every real `n × 3` matrix `U` with orthonormal columns `Uᵀ U = I₃` admits a nonsingular
`3 × 3` row submatrix `U_I` with `‖U_I⁻¹ y‖₂² ≤ ((9 + √41) / 12) * n * ‖y‖₂²` for all `y ∈ ℝ³`. -/
theorem gtz_unweighted_three {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin 3) ℝ)
    (hU : IsOrthonormalCols U) :
    ∃ e : Fin 3 ↪ Fin n,
      IsUnit (rowSubmatrix U e).det ∧
      ∀ y : Fin 3 → ℝ,
        ∑ j, ((rowSubmatrix U e)⁻¹.mulVec y j) ^ 2 ≤
          (((9 + Real.sqrt 41) / 12) * (n : ℝ)) * ∑ i, (y i) ^ 2 := by
  have hsq41 : (Real.sqrt 41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have h41_lt : Real.sqrt 41 < (7 : ℝ) := by
    have : (7 : ℝ) = Real.sqrt 49 := by norm_num
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hμ : 0 < (27 - 3 * Real.sqrt 41) / 10 := by linarith
  obtain ⟨e, hunit, hinv⟩ := unweighted_of_gtzWeightedAt hn hμ (gtzWeightedAt_three_cjs n) U hU
  refine ⟨e, hunit, ?_⟩
  intro y
  have heq : (n : ℝ) / ((27 - 3 * Real.sqrt 41) / 10) = ((9 + Real.sqrt 41) / 12) * (n : ℝ) := by
    have hne : (27 - 3 * Real.sqrt 41) ≠ 0 := by linarith
    field_simp [hne]
    nlinarith [hsq41]
  simpa [heq] using hinv y

end GtzCjs
