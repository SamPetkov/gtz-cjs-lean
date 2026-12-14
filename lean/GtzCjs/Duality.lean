import GtzCjs.SchurCjs

open scoped BigOperators Matrix

namespace GtzCjs

/-- Transpose lower bound for a square matrix: `‖B x‖² ≥ μ ‖x‖²` (`μ > 0`) implies
`‖Bᵀ v‖² ≥ μ ‖v‖²` for all `v`. -/
lemma transpose_lower_bound {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hB : ∀ x : Fin r → ℝ, μ * (∑ j, (x j) ^ 2) ≤ ∑ i, (B.mulVec x i) ^ 2) :
    ∀ v : Fin r → ℝ, μ * (∑ i, (v i) ^ 2) ≤ ∑ j, (Bᵀ.mulVec v j) ^ 2 := by
  obtain ⟨hunit, hinv⟩ := nonsingular_and_inv_bound B hμ hB
  intro v
  by_cases hv : ∑ i : Fin r, (v i) ^ 2 = 0
  · rw [hv, mul_zero]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hv_pos : 0 < ∑ i : Fin r, (v i) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hv)
  have hdot : ∑ i : Fin r, (v i) ^ 2 = ∑ j : Fin r, (Bᵀ.mulVec v j) * (B⁻¹.mulVec v j) := by
    have hmul : B.mulVec (B⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
    calc
      ∑ i : Fin r, (v i) ^ 2
          = ∑ i : Fin r, v i * (B.mulVec (B⁻¹.mulVec v) i) := by
            congr 1; ext i; rw [hmul]; ring
      _ = ∑ i : Fin r, ∑ j : Fin r, v i * (B i j * (B⁻¹.mulVec v j)) := by
            congr 1; ext i; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j : Fin r, ∑ i : Fin r, (B i j * v i) * (B⁻¹.mulVec v j) := by
            rw [Finset.sum_comm]; congr 1; ext j; congr 1; ext i; ring
      _ = ∑ j : Fin r, (Bᵀ.mulVec v j) * (B⁻¹.mulVec v j) := by
            congr 1; ext j; rw [← Finset.sum_mul]; rfl
  have hcs : (∑ i : Fin r, (v i) ^ 2) ^ 2 ≤
      (∑ j : Fin r, (Bᵀ.mulVec v j) ^ 2) * (∑ j : Fin r, (B⁻¹.mulVec v j) ^ 2) := by
    rw [hdot]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Bᵀ.mulVec v) (B⁻¹.mulVec v)
  have hinv_v := hinv v
  have hbt_nonneg : 0 ≤ ∑ j : Fin r, (Bᵀ.mulVec v j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hstep : (∑ i : Fin r, (v i) ^ 2) ^ 2 ≤
      (∑ j : Fin r, (Bᵀ.mulVec v j) ^ 2) * ((1 / μ) * ∑ i : Fin r, (v i) ^ 2) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hinv_v hbt_nonneg)
  have hdiv : ∑ i : Fin r, (v i) ^ 2 ≤ (1 / μ) * ∑ j : Fin r, (Bᵀ.mulVec v j) ^ 2 := by
    have : (∑ i : Fin r, (v i) ^ 2) * (∑ i : Fin r, (v i) ^ 2) ≤
        ((1 / μ) * ∑ j : Fin r, (Bᵀ.mulVec v j) ^ 2) * (∑ i : Fin r, (v i) ^ 2) := by
      linarith [show (∑ i : Fin r, (v i) ^ 2) ^ 2 = (∑ i, (v i) ^ 2) * (∑ i, (v i) ^ 2) by ring]
    exact le_of_mul_le_mul_right this hv_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hμ] at hdiv
  linarith

/-- Rectangular transpose upper bound: `‖Mᵀ v‖² ≤ C ‖v‖²` (`C ≥ 0`) implies `‖M y‖² ≤ C ‖y‖²`. -/
lemma rect_upper_bound_of_transpose {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hMT : ∀ v : Fin r → ℝ, ∑ j : Fin s, (Mᵀ.mulVec v j) ^ 2 ≤ C * ∑ i : Fin r, (v i) ^ 2) :
    ∀ y : Fin s → ℝ, ∑ i : Fin r, (M.mulVec y i) ^ 2 ≤ C * ∑ j : Fin s, (y j) ^ 2 := by
  intro y
  by_cases hMy : ∑ i : Fin r, (M.mulVec y i) ^ 2 = 0
  · rw [hMy]; exact mul_nonneg hC (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hMy_pos : 0 < ∑ i : Fin r, (M.mulVec y i) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hMy)
  let v : Fin r → ℝ := M.mulVec y
  have hdot : ∑ i : Fin r, (v i) ^ 2 = ∑ j : Fin s, (Mᵀ.mulVec v j) * y j := by
    calc
      ∑ i : Fin r, (v i) ^ 2
          = ∑ i : Fin r, v i * (∑ j : Fin s, M i j * y j) := by
            congr 1; ext i; dsimp [v]; simp only [Matrix.mulVec, dotProduct]; ring
      _ = ∑ i : Fin r, ∑ j : Fin s, (M i j * v i) * y j := by
            congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = ∑ j : Fin s, ∑ i : Fin r, (M i j * v i) * y j := Finset.sum_comm
      _ = ∑ j : Fin s, (Mᵀ.mulVec v j) * y j := by
            congr 1; ext j; rw [← Finset.sum_mul]; rfl
  have hcs : (∑ i : Fin r, (v i) ^ 2) ^ 2 ≤
      (∑ j : Fin s, (Mᵀ.mulVec v j) ^ 2) * (∑ j : Fin s, (y j) ^ 2) := by
    rw [hdot]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Mᵀ.mulVec v) y
  have hy_nonneg : 0 ≤ ∑ j : Fin s, (y j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hstep : (∑ i : Fin r, (v i) ^ 2) ^ 2 ≤
      (C * ∑ i : Fin r, (v i) ^ 2) * (∑ j : Fin s, (y j) ^ 2) :=
    le_trans hcs (mul_le_mul_of_nonneg_right (hMT v) hy_nonneg)
  have hmul : (∑ i : Fin r, (v i) ^ 2) * (∑ i : Fin r, (v i) ^ 2) ≤
      (C * ∑ j : Fin s, (y j) ^ 2) * (∑ i : Fin r, (v i) ^ 2) := by
    linarith [show (∑ i : Fin r, (v i) ^ 2) ^ 2 = (∑ i, (v i) ^ 2) * (∑ i, (v i) ^ 2) by ring]
  exact le_of_mul_le_mul_right hmul hMy_pos

/-- Existence of an orthonormal complement `W ∈ ℝ^{n × (n - r)}` for any `U ∈ ℝ^{n × r}`
with `Uᵀ U = I_r` (`r ≤ n`), proved elementarily by induction via Householder reflections. -/
lemma exists_orthonormal_complement :
    ∀ (r n : ℕ) (_ : r ≤ n) (U : Matrix (Fin n) (Fin r) ℝ),
      IsOrthonormalCols U →
      ∃ W : Matrix (Fin n) (Fin (n - r)) ℝ,
        IsOrthonormalCols W ∧ U * Uᵀ + W * Wᵀ = 1 := by
  intro r
  induction r with
  | zero =>
    intro n _ U _
    refine ⟨(1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.cast (Nat.sub_zero n)), ?_, ?_⟩
    · ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
    · ext i j; simp [Matrix.one_apply]
  | succ r ih =>
    intro n hrn U hU
    cases n with
    | zero => omega
    | succ m =>
      have hrm : r ≤ m := by omega
      -- Column 0 of U is a unit vector v₀ ∈ ℝ^{m+1}
      let v₀ : Fin (m + 1) → ℝ := fun i => U i 0
      have hv0_norm : ∑ i : Fin (m + 1), (v₀ i) ^ 2 = 1 := by
        have h00 := congr_fun (congr_fun hU 0) 0
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq, v₀] using h00
      obtain ⟨Q, hQorth, hQcol0⟩ := exists_orth_matrix_first_col v₀ hv0_norm
      have hQmul : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQorth
      -- Rotate U' = Qᵀ * U; column 0 is e₀, row 0 of cols 1..r is 0!
      let QU : Matrix (Fin (m + 1)) (Fin (r + 1)) ℝ := Qᵀ * U
      have hQU_orth : QUᵀ * QU = 1 := by
        dsimp only [QU]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Q, hQmul, Matrix.one_mul, hU]
      have hQU_col0 : ∀ i : Fin (m + 1), QU i 0 = if i = 0 then 1 else 0 := by
        intro i
        have h : QU i 0 = ∑ k : Fin (m + 1), Q k i * Q k 0 := by
          simp only [QU, Matrix.mul_apply, Matrix.transpose_apply, hQcol0, v₀]
        rw [h]
        have := congr_fun (congr_fun hQorth i) 0
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
      have hQU_row0 : ∀ j : Fin r, QU 0 j.succ = 0 := by
        intro j
        have h0j := congr_fun (congr_fun hQU_orth 0) j.succ
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          (Fin.succ_ne_zero j).symm, ↓reduceIte] at h0j
        simp_rw [hQU_col0] at h0j
        simpa using h0j
      -- Extract lower-right m × r block U_sub
      let U_sub : Matrix (Fin m) (Fin r) ℝ := fun i j => QU i.succ j.succ
      have hU_sub_orth : IsOrthonormalCols U_sub := by
        ext a b
        have hab := congr_fun (congr_fun hQU_orth a.succ) b.succ
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          Fin.succ_inj] at hab
        rw [Fin.sum_univ_succ] at hab
        simp only [hQU_row0, zero_mul, zero_add] at hab
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
        simpa [U_sub] using hab
      -- Apply induction hypothesis to U_sub (note (m + 1) - (r + 1) = m - r!)
      obtain ⟨W_sub, hW_sub_orth, hW_sub_comp⟩ := ih m hrm U_sub hU_sub_orth
      -- Embed W_sub with zero top row and rotate back by Q
      let W0 : Matrix (Fin (m + 1)) (Fin (m - r)) ℝ :=
        fun i k => Fin.cases 0 (fun i' => W_sub i' k) i
      let W : Matrix (Fin (m + 1)) (Fin ((m + 1) - (r + 1))) ℝ :=
        (Q * W0).submatrix id (Fin.cast (Nat.succ_sub_succ_eq_sub m r))
      have hW0_orth : W0ᵀ * W0 = 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
        rw [Fin.sum_univ_succ]
        have h0 : W0 0 a * W0 0 b = 0 := by simp [W0]
        rw [h0, zero_add]
        have := congr_fun (congr_fun hW_sub_orth a) b
        simpa [W0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
      have hsum_rot : QU * QUᵀ + W0 * W0ᵀ = 1 := by
        ext a b
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
        refine Fin.cases ?_ (fun a' => Fin.cases ?_ (fun b' => ?_) b) a
        · refine Fin.cases ?_ (fun b' => ?_) b
          · rw [Fin.sum_univ_succ]; simp [hQU_col0, hQU_row0, W0]
          · rw [Fin.sum_univ_succ]; simp [hQU_col0, hQU_row0, W0, (Fin.succ_ne_zero b').symm]
        · rw [Fin.sum_univ_succ]; simp [hQU_col0, hQU_row0, W0]
        · rw [Fin.sum_univ_succ]
          have h0 : QU a'.succ 0 * QU b'.succ 0 = 0 := by simp [hQU_col0]
          rw [h0, zero_add]
          have hcomp := congr_fun (congr_fun hW_sub_comp a') b'
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hcomp
          simpa [U_sub, W0, Fin.succ_inj] using hcomp
      refine ⟨W, ?_, ?_⟩
      · ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          W, Matrix.submatrix_apply, id]
        have hQW : (Q * W0)ᵀ * (Q * W0) = 1 := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQorth, Matrix.one_mul, hW0_orth]
        have h := congr_fun (congr_fun hQW (Fin.cast (Nat.succ_sub_succ_eq_sub m r) a))
          (Fin.cast (Nat.succ_sub_succ_eq_sub m r) b)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] at h
        refine Eq.trans ?_ (h.trans ?_)
        · apply Finset.sum_congr rfl
          intro x _
          congr 1
        · simp [Fin.ext_iff]
      · have hU_eq : U = Q * QU := by dsimp [QU]; rw [← Matrix.mul_assoc, hQmul, Matrix.one_mul]
        have hWW : W * Wᵀ = (Q * W0) * (Q * W0)ᵀ := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.submatrix_apply, id]
          exact Equiv.sum_comp (finCongr (Nat.succ_sub_succ_eq_sub m r))
            (fun k => (Q * W0) a k * (Q * W0) b k)
        rw [hU_eq, hWW]
        calc
          (Q * QU) * (Q * QU)ᵀ + (Q * W0) * (Q * W0)ᵀ
              = Q * (QU * QUᵀ + W0 * W0ᵀ) * Qᵀ := by
                simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Q * 1 * Qᵀ := by rw [hsum_rot]
          _ = 1 := by rw [Matrix.mul_one, hQmul]

/-- **Exact Orthogonal-Complement Duality (`t(r, n) = t(n - r, n)`):**
If `U ∈ ℝ^{n × r}` and `W ∈ ℝ^{n × (n - r)}` satisfy `Uᵀ U = I_r`, `Wᵀ W = I_{n-r}`,
and `U Uᵀ + W Wᵀ = I_n`, and `U_I` satisfies `‖U_I x‖² ≥ μ ‖x‖²` (`0 < μ ≤ 1`),
then the complementary `(n - r) × (n - r)` submatrix `W_{Iᶜ}` satisfies `‖W_{Iᶜ} y‖² ≥ μ ‖y‖²`. -/
theorem complement_submatrix_bound {n r : ℕ} (_hrn : r ≤ n) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (U : Matrix (Fin n) (Fin r) ℝ) (W : Matrix (Fin n) (Fin (n - r)) ℝ)
    (hW : IsOrthonormalCols W) (hcomp : U * Uᵀ + W * Wᵀ = 1)
    (eI : Fin r ↪ Fin n)
    (hUI : ∀ x : Fin r → ℝ, μ * ∑ j, (x j) ^ 2 ≤ ∑ i : Fin r, ((rowSubmatrix U eI).mulVec x i) ^ 2) :
    ∃ eJ : Fin (n - r) ↪ Fin n,
      IsUnit (rowSubmatrix W eJ).det ∧
      ∀ y : Fin (n - r) → ℝ,
        ∑ j, ((rowSubmatrix W eJ)⁻¹.mulVec y j) ^ 2 ≤ (1 / μ) * ∑ i, (y i) ^ 2 := by
  classical
  let I : Finset (Fin n) := Finset.univ.map eI
  have hI_card : I.card = r := by simp [I]
  let J : Finset (Fin n) := Iᶜ
  have hJ_card : J.card = n - r := by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
  let eqvJ : Fin (n - r) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ_card])).symm
  let eJ : Fin (n - r) ↪ Fin n := ⟨fun k => (eqvJ k).1, fun a b h => eqvJ.injective (Subtype.ext h)⟩
  -- Step 1: ‖U_Iᵀ v‖² ≥ μ ‖v‖²
  have hUIT : ∀ v : Fin r → ℝ, μ * ∑ i, (v i) ^ 2 ≤ ∑ j, ((rowSubmatrix U eI)ᵀ.mulVec v j) ^ 2 :=
    transpose_lower_bound (rowSubmatrix U eI) hμ hUI
  -- Step 2: From U Uᵀ + W Wᵀ = I_n, for any v supported on I, ‖U_Iᵀ v‖² + ‖W_Iᵀ v‖² = ‖v‖²
  let WI : Matrix (Fin r) (Fin (n - r)) ℝ := fun i k => W (eI i) k
  have hparseval_v : ∀ v : Fin r → ℝ,
      (∑ j : Fin r, ((rowSubmatrix U eI)ᵀ.mulVec v j) ^ 2) +
      (∑ k : Fin (n - r), (WIᵀ.mulVec v k) ^ 2) = ∑ i : Fin r, (v i) ^ 2 := by
    intro v
    -- Compute vᵀ (U_I U_Iᵀ + W_I W_Iᵀ) v = vᵀ I_r v
    have hblock : ∀ a b : Fin r,
        (∑ j : Fin r, U (eI a) j * U (eI b) j) + (∑ k : Fin (n - r), W (eI a) k * W (eI b) k) =
        if a = b then (1 : ℝ) else 0 := by
      intro a b
      have h := congr_fun (congr_fun hcomp (eI a)) (eI b)
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
      simpa [eI.injective.eq_iff] using h
    have hexpU : ∑ j : Fin r, ((rowSubmatrix U eI)ᵀ.mulVec v j) ^ 2 =
        ∑ a : Fin r, ∑ b : Fin r, (∑ j : Fin r, U (eI a) j * U (eI b) j) * (v a * v b) := by
      calc
        ∑ j : Fin r, (∑ a : Fin r, U (eI a) j * v a) ^ 2
            = ∑ j : Fin r, ∑ a : Fin r, ∑ b : Fin r, (U (eI a) j * U (eI b) j) * (v a * v b) := by
              congr 1; ext j; rw [sq, Finset.sum_mul]; congr 1; ext a; rw [Finset.mul_sum]; congr 1; ext b; ring
        _ = ∑ a : Fin r, ∑ b : Fin r, (∑ j : Fin r, U (eI a) j * U (eI b) j) * (v a * v b) := by
              rw [Finset.sum_comm]; congr 1; ext a; rw [Finset.sum_comm]; congr 1; ext b; rw [Finset.sum_mul]
    have hexpW : ∑ k : Fin (n - r), (WIᵀ.mulVec v k) ^ 2 =
        ∑ a : Fin r, ∑ b : Fin r, (∑ k : Fin (n - r), W (eI a) k * W (eI b) k) * (v a * v b) := by
      calc
        ∑ k : Fin (n - r), (∑ a : Fin r, W (eI a) k * v a) ^ 2
            = ∑ k : Fin (n - r), ∑ a : Fin r, ∑ b : Fin r, (W (eI a) k * W (eI b) k) * (v a * v b) := by
              congr 1; ext k; rw [sq, Finset.sum_mul]; congr 1; ext a; rw [Finset.mul_sum]; congr 1; ext b; ring
        _ = ∑ a : Fin r, ∑ b : Fin r, (∑ k : Fin (n - r), W (eI a) k * W (eI b) k) * (v a * v b) := by
              rw [Finset.sum_comm]; congr 1; ext a; rw [Finset.sum_comm]; congr 1; ext b; rw [Finset.sum_mul]
    rw [hexpU, hexpW, ← Finset.sum_add_distrib]
    have hinner : ∀ a : Fin r,
        (∑ b : Fin r, (∑ j : Fin r, U (eI a) j * U (eI b) j) * (v a * v b)) +
        (∑ b : Fin r, (∑ k : Fin (n - r), W (eI a) k * W (eI b) k) * (v a * v b)) = (v a) ^ 2 := by
      intro a
      rw [← Finset.sum_add_distrib]
      have : ∀ b : Fin r,
          (∑ j : Fin r, U (eI a) j * U (eI b) j) * (v a * v b) +
          (∑ k : Fin (n - r), W (eI a) k * W (eI b) k) * (v a * v b) =
          (if a = b then (1 : ℝ) else 0) * (v a * v b) := by
        intro b; rw [← add_mul, hblock a b]
      simp_rw [this]; simp [sq]
    simp_rw [hinner]
  have hWIT_le : ∀ v : Fin r → ℝ,
      ∑ k : Fin (n - r), (WIᵀ.mulVec v k) ^ 2 ≤ (1 - μ) * ∑ i : Fin r, (v i) ^ 2 := by
    intro v
    have h1 := hUIT v
    have h2 := hparseval_v v
    linarith
  -- Step 3: ‖W_I y‖² ≤ (1 - μ) ‖y‖²
  have hWI_le : ∀ y : Fin (n - r) → ℝ,
      ∑ i : Fin r, (WI.mulVec y i) ^ 2 ≤ (1 - μ) * ∑ k : Fin (n - r), (y k) ^ 2 :=
    rect_upper_bound_of_transpose WI (sub_nonneg.mpr hμ1) hWIT_le
  -- Step 4: ‖W_J y‖² = ‖y‖² - ‖W_I y‖² ≥ μ ‖y‖²
  have hWJ_ge : ∀ y : Fin (n - r) → ℝ,
      μ * ∑ k : Fin (n - r), (y k) ^ 2 ≤ ∑ i : Fin (n - r), ((rowSubmatrix W eJ).mulVec y i) ^ 2 := by
    intro y
    have htot := (isOrthonormalCols_iff_sum_sq W).mp hW y
    have hpart : ∑ l : Fin n, (∑ k : Fin (n - r), W l k * y k) ^ 2 =
        (∑ l ∈ I, (∑ k : Fin (n - r), W l k * y k) ^ 2) +
        (∑ l ∈ J, (∑ k : Fin (n - r), W l k * y k) ^ 2) := by
      have hdisj : Disjoint I J := disjoint_compl_right
      have hunion : I ∪ J = Finset.univ := Finset.union_compl I
      rw [← Finset.sum_union hdisj, hunion]
    have hsumI : ∑ l ∈ I, (∑ k : Fin (n - r), W l k * y k) ^ 2 = ∑ i : Fin r, (WI.mulVec y i) ^ 2 := by
      simp only [I, Finset.sum_map]; rfl
    have hsumJ : ∑ l ∈ J, (∑ k : Fin (n - r), W l k * y k) ^ 2 =
        ∑ i : Fin (n - r), ((rowSubmatrix W eJ).mulVec y i) ^ 2 := by
      rw [← Finset.sum_coe_sort J (fun l => (∑ k : Fin (n - r), W l k * y k) ^ 2)]
      exact (Equiv.sum_comp eqvJ (fun l : J => (∑ k : Fin (n - r), W l.1 k * y k) ^ 2)).symm
    have hle := hWI_le y
    linarith
  exact ⟨eJ, nonsingular_and_inv_bound (rowSubmatrix W eJ) hμ hWJ_ge⟩

/-- **UNWEIGHTED CORANK-3 COROLLARY (ALL `n ≥ 4`, `r = n - 3`):**
By orthogonal-complement duality, every real `n × (n - 3)` matrix `W` with orthonormal columns
admits a nonsingular `(n - 3) × (n - 3)` row submatrix `W_J` with
`‖W_J⁻¹ y‖₂² ≤ ((9 + √41)/12) * n * ‖y‖₂²` for all `y ∈ ℝ^{n-3}`. -/
theorem gtz_unweighted_corank_three {n : ℕ} (hn : 3 ≤ n) (W : Matrix (Fin n) (Fin (n - 3)) ℝ)
    (hW : IsOrthonormalCols W) :
    ∃ eJ : Fin (n - 3) ↪ Fin n,
      IsUnit (rowSubmatrix W eJ).det ∧
      ∀ y : Fin (n - 3) → ℝ,
        ∑ j, ((rowSubmatrix W eJ)⁻¹.mulVec y j) ^ 2 ≤
          (((9 + Real.sqrt 41) / 12) * (n : ℝ)) * ∑ i, (y i) ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hsub : n - (n - 3) = 3 := by omega
  obtain ⟨U0, hU0_orth, hcomp0⟩ := exists_orthonormal_complement (n - 3) n (Nat.sub_le n 3) W hW
  let U : Matrix (Fin n) (Fin 3) ℝ := U0.submatrix id (Fin.cast hsub.symm)
  have hU_orth : IsOrthonormalCols U := by
    ext a b
    have h := congr_fun (congr_fun hU0_orth (Fin.cast hsub.symm a)) (Fin.cast hsub.symm b)
    simpa [U, IsOrthonormalCols, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.ext_iff] using h
  have hcomp : U * Uᵀ + W * Wᵀ = 1 := by
    have hUU : U * Uᵀ = U0 * U0ᵀ := by
      ext a b
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
      exact Equiv.sum_comp (finCongr hsub.symm) (fun k => U0 a k * U0 b k)
    rw [hUU, add_comm]; exact hcomp0
  -- Apply unweighted rank-3 CJS theorem to U!
  have hsq41 : (Real.sqrt 41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have h41_lt : Real.sqrt 41 < (7 : ℝ) := by
    have : (7 : ℝ) = Real.sqrt 49 := by norm_num
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h41_gt : (6 : ℝ) < Real.sqrt 41 := by
    have : (6 : ℝ) = Real.sqrt 36 := by norm_num
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set lam3 : ℝ := (27 - 3 * Real.sqrt 41) / 10
  have hlam3_pos : 0 < lam3 := by dsimp [lam3]; linarith
  have hlam3_lt1 : lam3 < 1 := by dsimp [lam3]; linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hμ_pos : 0 < lam3 / (n : ℝ) := div_pos hlam3_pos hnR
  have hμ_le1 : lam3 / (n : ℝ) ≤ 1 := by rw [div_le_one hnR]; linarith
  -- Extract eI for U with lower bound lam3 / n
  obtain ⟨eI, hunitI, hinvI⟩ := unweighted_of_gtzWeightedAt hn_pos hlam3_pos (gtzWeightedAt_three_cjs n) U hU_orth
  have hUI_lb : ∀ x : Fin 3 → ℝ,
      (lam3 / (n : ℝ)) * ∑ j, (x j) ^ 2 ≤ ∑ i : Fin 3, ((rowSubmatrix U eI).mulVec x i) ^ 2 := by
    intro x
    let y := (rowSubmatrix U eI).mulVec x
    have hy := hinvI y
    have hmul : (rowSubmatrix U eI)⁻¹.mulVec y = x := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunitI, Matrix.one_mulVec]
    rw [hmul] at hy
    rw [div_mul_eq_mul_div, div_le_iff₀ hnR]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam3_pos] at hy
    linarith
  obtain ⟨eJ, hunitJ, hinvJ⟩ := complement_submatrix_bound hn hμ_pos hμ_le1 U W hW hcomp eI hUI_lb
  refine ⟨eJ, hunitJ, ?_⟩
  intro y
  have h1 := hinvJ y
  have heq : 1 / (lam3 / (n : ℝ)) = ((9 + Real.sqrt 41) / 12) * (n : ℝ) := by
    rw [one_div_div]
    dsimp only [lam3]
    have hne : (27 - 3 * Real.sqrt 41) ≠ 0 := by linarith
    field_simp [hne]
    nlinarith [hsq41]
  simpa [heq] using h1

end GtzCjs
