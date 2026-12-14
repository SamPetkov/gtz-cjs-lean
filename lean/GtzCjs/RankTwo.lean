import GtzCjs.Caratheodory

open scoped BigOperators

namespace GtzCjs

/-- Base case `n = 2, r = 2`: `I = univ` works because `w i ≤ 1`. -/
lemma gtzWeightedAt_two_of_eq_two : GtzWeightedAt 2 2 1 := by
  intro a w hframe
  refine ⟨Finset.univ, by simp, ?_⟩
  intro x
  rw [one_mul, ← hframe.2.2 x]
  apply Finset.sum_le_sum
  intro i _
  have hwi_le : w i ≤ 1 := by
    have hsum := hframe.2.1
    have hle : w i ≤ ∑ j : Fin 2, w j :=
      Finset.single_le_sum (fun j _ => le_of_lt (hframe.1 j)) (Finset.mem_univ i)
    linarith
  nlinarith [sq_nonneg (∑ j : Fin 2, a i j * x j)]

/-- Impossible for a weighted frame of rank `r` to have `n < r` rows. -/
lemma card_ge_rank_of_isWeightedFrame {n r : ℕ} {a : Fin n → Fin r → ℝ} {w : Fin n → ℝ}
    (hframe : IsWeightedFrame n r a w) : r ≤ n := by
  by_contra hlt
  push Not at hlt
  let L : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => ∑ j : Fin r, a i j * x j
      map_add' := fun x y => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [mul_left_comm, Finset.mul_sum] }
  have hfin : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (Fin r → ℝ) := by
    simp [hlt]
  have hker : ∃ x : Fin r → ℝ, x ≠ 0 ∧ L x = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      exact h x hne hx
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨x, hxne, hxker⟩ := hker
  have hzero : ∑ j : Fin r, (x j) ^ 2 = 0 := by
    rw [← hframe.2.2 x]
    apply Finset.sum_eq_zero
    intro i _
    have hi : ∑ j : Fin r, a i j * x j = 0 := congr_fun hxker i
    simp [hi]
  have hall : ∀ j : Fin r, x j = 0 := fun j =>
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x k)).mp hzero j (Finset.mem_univ j))
  exact hxne (funext hall)

/-- Key `n = 3, r = 2` base case (Bonan Sun, arXiv:2611.34506 Section 2):
using a nonzero vector `v ∈ range(U)⊥` and Cauchy–Schwarz on the two smallest `v_i² / (1 - w_i)`. -/
lemma gtzWeightedAt_two_of_eq_three : GtzWeightedAt 3 2 1 := by
  intro a w hframe
  have hw_pos : ∀ i : Fin 3, 0 < w i := hframe.1
  have hw_sum : ∑ i : Fin 3, w i ≤ 1 := hframe.2.1
  have hw_lt_one : ∀ i : Fin 3, w i < 1 := by
    intro i
    have hother : ∃ j : Fin 3, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨j, hji⟩ := hother
    have hle : w i + w j ≤ ∑ k : Fin 3, w k := by
      have hpair : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => le_of_lt (hw_pos k))
      rwa [Finset.sum_pair hji.symm] at hsum_pair
    linarith [hw_pos j]
  -- Let u i j = sqrt(w i) * a i j. Find nonzero v ∈ ℝ^3 orthogonal to both columns of u.
  let u : Fin 3 → Fin 2 → ℝ := fun i j => Real.sqrt (w i) * a i j
  let Φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v j => ∑ i : Fin 3, v i * u i j
      map_add' := fun v₁ v₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hv_exists : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ Φ v = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hne; exact h v hne hv
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  obtain ⟨v, hv_ne, hv_ker⟩ := hv_exists
  -- Pick k₀ ∈ Fin 3 maximizing v_k^2 / (1 - w_k)
  obtain ⟨k₀, _, hk₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun k => (v k) ^ 2 / (1 - w k)) Finset.univ_nonempty
  have hvk₀_ne : v k₀ ≠ 0 := by
    intro h0
    have hall : ∀ k : Fin 3, v k = 0 := by
      intro k
      have hle := hk₀_max k (Finset.mem_univ k)
      rw [h0, zero_pow (by norm_num), zero_div] at hle
      have hden : 0 < 1 - w k := sub_pos.mpr (hw_lt_one k)
      have hsq : (v k) ^ 2 ≤ 0 := by
        have h1 := (div_le_iff₀ hden).mp hle
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact hv_ne (funext hall)
  have hvk₀_sq_pos : 0 < (v k₀) ^ 2 := sq_pos_of_ne_zero hvk₀_ne
  -- Choose I = univ \ {k₀}, which has cardinality 2
  let I : Finset (Fin 3) := Finset.univ.erase k₀
  have hI_card : I.card = 2 := by simp [I]
  refine ⟨I, hI_card, ?_⟩
  intro x
  rw [one_mul]
  -- Define z i = ∑ j, u i j * x j = sqrt(w i) * (∑ j, a i j * x j)
  let z : Fin 3 → ℝ := fun i => ∑ j : Fin 2, u i j * x j
  have hz_norm : ∑ i : Fin 3, (z i) ^ 2 = ∑ j : Fin 2, (x j) ^ 2 := by
    rw [← hframe.2.2 x]
    congr 1; ext i
    have hzi : z i = Real.sqrt (w i) * ∑ j : Fin 2, a i j * x j := by
      dsimp [z, u]; rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [hzi, mul_pow, Real.sq_sqrt (le_of_lt (hw_pos i))]
  have hz_orth : ∑ i : Fin 3, v i * z i = 0 := by
    calc
      ∑ i : Fin 3, v i * z i
          = ∑ i : Fin 3, ∑ j : Fin 2, (v i * u i j) * x j := by
            congr 1; ext i; dsimp [z]; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = ∑ j : Fin 2, (∑ i : Fin 3, v i * u i j) * x j := by
            rw [Finset.sum_comm]; congr 1; ext j; rw [Finset.sum_mul]
      _ = 0 := by
            apply Finset.sum_eq_zero; intro j _
            have hj : ∑ i : Fin 3, v i * u i j = 0 := congr_fun hv_ker j
            simp [hj]
  have hvk0z : v k₀ * z k₀ = - ∑ i ∈ I, v i * z i := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => v i * z i) (Finset.mem_univ k₀)
    change v k₀ * z k₀ + ∑ i ∈ I, v i * z i = ∑ i : Fin 3, v i * z i at hsplit
    linarith
  -- Cauchy-Schwarz on I: (∑_{i ∈ I} v_i z_i)^2 ≤ (∑_{i ∈ I} w_i v_i^2/(1-w_i)) * (∑_{i ∈ I} (1-w_i)/w_i * z_i^2)
  have hcs : (v k₀ * z k₀) ^ 2 ≤
      (∑ i ∈ I, w i * (v i) ^ 2 / (1 - w i)) * (∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2) := by
    rw [hvk0z, neg_sq]
    let f : Fin 3 → ℝ := fun i => Real.sqrt (w i / (1 - w i)) * v i
    let g : Fin 3 → ℝ := fun i => Real.sqrt ((1 - w i) / w i) * z i
    have hfg : ∀ i ∈ I, f i * g i = v i * z i := by
      intro i _
      dsimp [f, g]
      have h1 : 0 < w i := hw_pos i
      have h2 : 0 < 1 - w i := sub_pos.mpr (hw_lt_one i)
      have hprod : Real.sqrt (w i / (1 - w i)) * Real.sqrt ((1 - w i) / w i) = 1 := by
        rw [← Real.sqrt_mul (le_of_lt (div_pos h1 h2))]
        have : w i / (1 - w i) * ((1 - w i) / w i) = 1 := by
          field_simp [ne_of_gt h1, ne_of_gt h2]
        rw [this, Real.sqrt_one]
      calc
        Real.sqrt (w i / (1 - w i)) * v i * (Real.sqrt ((1 - w i) / w i) * z i)
            = (Real.sqrt (w i / (1 - w i)) * Real.sqrt ((1 - w i) / w i)) * (v i * z i) := by ring
        _ = v i * z i := by rw [hprod, one_mul]
    have hf2 : ∀ i ∈ I, (f i) ^ 2 = w i * (v i) ^ 2 / (1 - w i) := by
      intro i _
      dsimp [f]
      rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos (hw_pos i) (sub_pos.mpr (hw_lt_one i))))]
      ring
    have hg2 : ∀ i ∈ I, (g i) ^ 2 = (1 - w i) / w i * (z i) ^ 2 := by
      intro i _
      dsimp [g]
      rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos (sub_pos.mpr (hw_lt_one i)) (hw_pos i)))]
    have hsum_fg : ∑ i ∈ I, v i * z i = ∑ i ∈ I, f i * g i :=
      Finset.sum_congr rfl fun i hi => (hfg i hi).symm
    rw [hsum_fg]
    calc
      (∑ i ∈ I, f i * g i) ^ 2
          ≤ (∑ i ∈ I, (f i) ^ 2) * (∑ i ∈ I, (g i) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq I f g
      _ = (∑ i ∈ I, w i * (v i) ^ 2 / (1 - w i)) * (∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2) := by
          rw [Finset.sum_congr rfl hf2, Finset.sum_congr rfl hg2]
  -- Bound the first factor by (v k₀)^2
  have hfirst : ∑ i ∈ I, w i * (v i) ^ 2 / (1 - w i) ≤ (v k₀) ^ 2 := by
    have hstep1 : ∑ i ∈ I, w i * (v i) ^ 2 / (1 - w i) ≤
        ∑ i ∈ I, w i * ((v k₀) ^ 2 / (1 - w k₀)) := by
      apply Finset.sum_le_sum
      intro i _
      have hle := hk₀_max i (Finset.mem_univ i)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hle (le_of_lt (hw_pos i))
    have hsum_wI : ∑ i ∈ I, w i ≤ 1 - w k₀ := by
      have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k₀)
      change w k₀ + ∑ i ∈ I, w i = ∑ i : Fin 3, w i at hsplit
      linarith
    have hstep2 : ∑ i ∈ I, w i * ((v k₀) ^ 2 / (1 - w k₀)) =
        (∑ i ∈ I, w i) * ((v k₀) ^ 2 / (1 - w k₀)) := by
      rw [← Finset.sum_mul]
    have hden_pos : 0 < 1 - w k₀ := sub_pos.mpr (hw_lt_one k₀)
    have hstep3 : (∑ i ∈ I, w i) * ((v k₀) ^ 2 / (1 - w k₀)) ≤ (v k₀) ^ 2 := by
      have hq_nonneg : 0 ≤ (v k₀) ^ 2 / (1 - w k₀) := div_nonneg (sq_nonneg _) (le_of_lt hden_pos)
      calc
        (∑ i ∈ I, w i) * ((v k₀) ^ 2 / (1 - w k₀))
            ≤ (1 - w k₀) * ((v k₀) ^ 2 / (1 - w k₀)) := mul_le_mul_of_nonneg_right hsum_wI hq_nonneg
        _ = (v k₀) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hden_pos)
    linarith
  have hsecond_nonneg : 0 ≤ ∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (le_of_lt (sub_pos.mpr (hw_lt_one i))) (le_of_lt (hw_pos i))) (sq_nonneg _)
  have hzk0 : (z k₀) ^ 2 ≤ ∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2 := by
    have hmul : (v k₀) ^ 2 * (z k₀) ^ 2 ≤ (v k₀) ^ 2 * ∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2 := by
      calc
        (v k₀) ^ 2 * (z k₀) ^ 2 = (v k₀ * z k₀) ^ 2 := by ring
        _ ≤ (∑ i ∈ I, w i * (v i) ^ 2 / (1 - w i)) * (∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2) := hcs
        _ ≤ (v k₀) ^ 2 * (∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2) :=
            mul_le_mul_of_nonneg_right hfirst hsecond_nonneg
    exact le_of_mul_le_mul_left hmul hvk₀_sq_pos
  -- Finally, ∑_j x_j^2 = (z k₀)^2 + ∑_{i ∈ I} (z i)^2 ≤ ∑_{i ∈ I} (z i)^2 / w i = ∑_{i ∈ I} (a_i · x)^2!
  have hsplit_z : ∑ i : Fin 3, (z i) ^ 2 = (z k₀) ^ 2 + ∑ i ∈ I, (z i) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun i => (z i) ^ 2) (Finset.mem_univ k₀)).symm
  have hcombine : ∑ i ∈ I, (1 - w i) / w i * (z i) ^ 2 + ∑ i ∈ I, (z i) ^ 2 =
      ∑ i ∈ I, (∑ j : Fin 2, a i j * x j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hzi : (z i) ^ 2 = w i * (∑ j : Fin 2, a i j * x j) ^ 2 := by
      have : z i = Real.sqrt (w i) * ∑ j : Fin 2, a i j * x j := by
        dsimp [z, u]; rw [Finset.mul_sum]; congr 1; ext j; ring
      rw [this, mul_pow, Real.sq_sqrt (le_of_lt (hw_pos i))]
    rw [hzi]
    have hwi_ne : w i ≠ 0 := ne_of_gt (hw_pos i)
    field_simp [hwi_ne]
    ring
  linarith

/-- Self-contained proof of Bonan Sun's Weighted GTZ Theorem for `r = 2` (all `n ≥ 2`). -/
theorem gtzWeightedAt_two (n : ℕ) : GtzWeightedAt n 2 1 := by
  apply gtzWeightedAt_of_le_dimSym (r := 2) (μ := 1)
  intro m hm a w hframe
  have hge : 2 ≤ m := card_ge_rank_of_isWeightedFrame hframe
  have hle3 : m ≤ 3 := by omega
  interval_cases m
  · exact gtzWeightedAt_two_of_eq_two a w hframe
  · exact gtzWeightedAt_two_of_eq_three a w hframe

end GtzCjs
