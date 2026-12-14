import GtzCjs.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace GtzCjs

/-- Upper-triangular pair indices `{(j, k) : Fin r × Fin r | j ≤ k}` of cardinality `r(r+1)/2`. -/
abbrev SymIdx (r : ℕ) := { p : Fin r × Fin r // p.1 ≤ p.2 }

lemma card_symIdx (r : ℕ) : Fintype.card (SymIdx r) = r * (r + 1) / 2 := by
  have h1 : Fintype.card (SymIdx r) = ∑ j : Fin r, (r - j.1) := by
    classical
    rw [Fintype.card_subtype]
    have hfilt : ∀ j : Fin r, (Finset.univ.filter (fun k : Fin r => j ≤ k)).card = r - j.1 := by
      intro j
      have hbij : Finset.univ.filter (fun k : Fin r => j ≤ k) =
          (Finset.Ico j.1 r).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro hk; exact ⟨k.1, ⟨hk, k.2⟩, rfl⟩
        · rintro ⟨m, ⟨hm1, _⟩, rfl⟩; exact hm1
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Ico]
      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
    calc
      (Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2)).card
          = ∑ j : Fin r, (Finset.univ.filter (fun k : Fin r => j ≤ k)).card := by
            have hbi : Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≤ p.2) =
                Finset.univ.biUnion (fun j : Fin r =>
                  (Finset.univ.filter (fun k : Fin r => j ≤ k)).image (fun k => (j, k))) := by
              ext ⟨j, k⟩; simp
            rw [hbi, Finset.card_biUnion]
            · congr 1; ext j
              rw [Finset.card_image_of_injective]
              intro k₁ k₂ h; exact (Prod.mk.inj h).2
            · intro j₁ _ j₂ _ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro ⟨a, b⟩ h1 h2
              simp at h1 h2
              exact hne (h1.2.trans h2.2.symm)
      _ = ∑ j : Fin r, (r - j.1) := by congr 1; ext j; exact hfilt j
  rw [h1]
  have hsum : ∀ n : ℕ, ∑ j : Fin n, (n - j.1) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
      have hmul : (n + 1) * (n + 1 + 1) = 2 * (n + 1) + n * (n + 1) := by ring
      omega
  exact hsum r

/-- One step of Carathéodory row elimination: whenever `n > r(r+1)/2`, any `n`-row weighted frame
eliminates at least one row to an `m`-row weighted frame (`m < n`) using a subset of the same atoms. -/
lemma caratheodory_step {n r : ℕ} (hgt : r * (r + 1) / 2 < n)
    (a : Fin n → Fin r → ℝ) (w : Fin n → ℝ) (hframe : IsWeightedFrame n r a w) :
    ∃ (m : ℕ) (_ : m < n) (ι : Fin m ↪ Fin n) (w' : Fin m → ℝ),
      IsWeightedFrame m r (a ∘ ι) w' := by
  classical
  -- Linear map Φ : (Fin n → ℝ) →ₗ[ℝ] (SymIdx r → ℝ), sending γ ↦ (∑ i, γ_i a_{i,j} a_{i,k})_{j ≤ k}
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (SymIdx r → ℝ) :=
    { toFun := fun γ p => ∑ i : Fin n, γ i * (a i p.1.1 * a i p.1.2)
      map_add' := fun γ₁ γ₂ => by ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c γ => by ext p; simp [mul_assoc, Finset.mul_sum] }
  have hfin_lt : Module.finrank ℝ (SymIdx r → ℝ) < Module.finrank ℝ (Fin n → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_fin, card_symIdx]
    exact hgt
  have hker_nontriv : ∃ γ : Fin n → ℝ, γ ≠ 0 ∧ Φ γ = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro γ hγ
      by_contra hne
      exact h γ hne hγ
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨γ₀, hγ₀_ne, hγ₀_ker⟩ := hker_nontriv
  -- Orient γ so that ∑ i, γ i ≤ 0
  let γ : Fin n → ℝ := if ∑ i, γ₀ i ≤ 0 then γ₀ else -γ₀
  have hγ_ne : γ ≠ 0 := by
    dsimp [γ]; split_ifs
    · exact hγ₀_ne
    · exact neg_ne_zero.mpr hγ₀_ne
  have hγ_sum : ∑ i : Fin n, γ i ≤ 0 := by
    dsimp [γ]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; linarith
  have hγ_ker : ∀ p : SymIdx r, ∑ i : Fin n, γ i * (a i p.1.1 * a i p.1.2) = 0 := by
    intro p
    have hp := congr_fun hγ₀_ker p
    dsimp [Φ] at hp
    dsimp [γ]; split_ifs
    · exact hp
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hp, neg_zero]
  have hγ_quad : ∀ x : Fin r → ℝ, ∑ i : Fin n, γ i * (∑ j, a i j * x j) ^ 2 = 0 := by
    intro x
    have hsym : ∀ j k : Fin r, ∑ i : Fin n, γ i * (a i j * a i k) = 0 := by
      intro j k
      rcases le_total j k with hjk | hkj
      · exact hγ_ker ⟨(j, k), hjk⟩
      · simpa [mul_comm (a _ j)] using hγ_ker ⟨(k, j), hkj⟩
    calc
      ∑ i : Fin n, γ i * (∑ j : Fin r, a i j * x j) ^ 2
          = ∑ i : Fin n, ∑ j : Fin r, ∑ k : Fin r, (γ i * (a i j * a i k)) * (x j * x k) := by
            congr 1; ext i
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            congr 1; ext j
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1; ext k; ring
      _ = ∑ j : Fin r, ∑ k : Fin r, (∑ i : Fin n, γ i * (a i j * a i k)) * (x j * x k) := by
            rw [Finset.sum_comm]; congr 1; ext j
            rw [Finset.sum_comm]; congr 1; ext k
            rw [Finset.sum_mul]
      _ = 0 := by simp [hsym]
  -- There must exist at least one index with γ i < 0
  have hneg_nonempty : (Finset.univ.filter (fun i : Fin n => γ i < 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin n, 0 ≤ γ i := by
      intro i
      by_contra hlt
      push Not at hlt
      have : i ∈ Finset.univ.filter (fun i : Fin n => γ i < 0) := by simp [hlt]
      rw [hemp] at this; simp at this
    have hzero : ∀ i : Fin n, γ i = 0 := by
      have hs0 : ∑ i : Fin n, γ i = 0 := le_antisymm hγ_sum (Finset.sum_nonneg fun i _ => hall i)
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hall j).mp hs0 i (Finset.mem_univ i)
    exact hγ_ne (funext hzero)
  -- Pick i₀ minimizing w i / (-γ i) over {i | γ i < 0}
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun i : Fin n => γ i < 0))
      (fun i => w i / (-γ i)) hneg_nonempty
  have hi₀_neg : γ i₀ < 0 := (Finset.mem_filter.mp hi₀_mem).2
  let θ : ℝ := w i₀ / (-γ i₀)
  have hθ_pos : 0 < θ := div_pos (hframe.1 i₀) (neg_pos.mpr hi₀_neg)
  let w_new : Fin n → ℝ := fun i => w i + θ * γ i
  have hw_new_nonneg : ∀ i : Fin n, 0 ≤ w_new i := by
    intro i
    dsimp [w_new]
    by_cases hgi : γ i < 0
    · have hle : θ ≤ w i / (-γ i) := hi₀_min i (by simp [hgi])
      have hneg_pos : 0 < -γ i := neg_pos.mpr hgi
      have hmul : θ * (-γ i) ≤ w i := (le_div_iff₀ hneg_pos).mp hle
      linarith
    · push Not at hgi
      have := hframe.1 i
      nlinarith
  have hw_new_i0 : w_new i₀ = 0 := by
    dsimp [w_new, θ]
    have hne : γ i₀ ≠ 0 := ne_of_lt hi₀_neg
    field_simp [hne]
    ring
  -- Support S = {i | 0 < w_new i} does not contain i₀, so S.card < n
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < w_new i)
  have hi₀_not_S : i₀ ∉ S := by simp [S, hw_new_i0]
  have hS_lt : S.card < n := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (by
      intro h; exact hi₀_not_S (h ▸ Finset.mem_univ i₀))
    simpa using Finset.card_lt_card hss
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let ι : Fin S.card ↪ Fin n := ⟨fun k => (eqv k).1, fun k₁ k₂ h => eqv.injective (Subtype.ext h)⟩
  let w' : Fin S.card → ℝ := fun k => w_new (ι k)
  refine ⟨S.card, hS_lt, ι, w', ?_, ?_, ?_⟩
  · intro k
    exact (Finset.mem_filter.mp (eqv k).2).2
  · have hsum_S : ∑ k : Fin S.card, w' k = ∑ i ∈ S, w_new i := by
      rw [← Finset.sum_coe_sort S w_new]
      exact Equiv.sum_comp eqv (fun i : S => w_new i.1)
    have hsum_all : ∑ i ∈ S, w_new i = ∑ i : Fin n, w_new i := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hiS
      have hnot : ¬ (0 < w_new i) := by simpa [S] using hiS
      linarith [hw_new_nonneg i]
    rw [hsum_S, hsum_all]
    have hexp : ∑ i : Fin n, w_new i = (∑ i, w i) + θ * (∑ i, γ i) := by
      simp only [w_new, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    have h1 := hframe.2.1
    nlinarith
  · intro x
    have hsum_S : ∑ k : Fin S.card, w' k * (∑ j, (a ∘ ι) k j * x j) ^ 2 =
        ∑ i ∈ S, w_new i * (∑ j, a i j * x j) ^ 2 := by
      rw [← Finset.sum_coe_sort S (fun i => w_new i * (∑ j, a i j * x j) ^ 2)]
      exact Equiv.sum_comp eqv (fun i : S => w_new i.1 * (∑ j, a i.1 j * x j) ^ 2)
    have hsum_all : ∑ i ∈ S, w_new i * (∑ j, a i j * x j) ^ 2 =
        ∑ i : Fin n, w_new i * (∑ j, a i j * x j) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hiS
      have hnot : ¬ (0 < w_new i) := by simpa [S] using hiS
      have h0 : w_new i = 0 := le_antisymm (not_lt.mp hnot) (hw_new_nonneg i)
      simp [h0]
    rw [hsum_S, hsum_all]
    have hexp : ∑ i : Fin n, w_new i * (∑ j, a i j * x j) ^ 2 =
        (∑ i : Fin n, w i * (∑ j, a i j * x j) ^ 2) +
        θ * (∑ i : Fin n, γ i * (∑ j, a i j * x j) ^ 2) := by
      simp only [w_new, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hexp, hframe.2.2 x, hγ_quad x, mul_zero, add_zero]

/-- Repeated Carathéodory row elimination: any `n`-row weighted frame reduces to an `m`-row
weighted frame with `m ≤ r(r+1)/2` using a subset of the original atoms. -/
theorem exists_reduced_weighted_frame :
    ∀ (n r : ℕ) (a : Fin n → Fin r → ℝ) (w : Fin n → ℝ), IsWeightedFrame n r a w →
      ∃ (m : ℕ) (_ : m ≤ r * (r + 1) / 2) (ι : Fin m ↪ Fin n) (w' : Fin m → ℝ),
        IsWeightedFrame m r (a ∘ ι) w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r a w hframe
    by_cases hle : n ≤ r * (r + 1) / 2
    · exact ⟨n, hle, Function.Embedding.refl _, w, hframe⟩
    · push Not at hle
      obtain ⟨m, hlt, ι₁, w₁, hf₁⟩ := caratheodory_step hle a w hframe
      obtain ⟨m₂, hm₂, ι₂, w₂, hf₂⟩ := ih m hlt r (a ∘ ι₁) w₁ hf₁
      exact ⟨m₂, hm₂, ι₂.trans ι₁, w₂, hf₂⟩

/-- If `GtzWeightedAt m r μ` holds for all `m ≤ r(r+1)/2`, then it holds for ALL `n`. -/
theorem gtzWeightedAt_of_le_dimSym {r : ℕ} {μ : ℝ}
    (hsmall : ∀ m, m ≤ r * (r + 1) / 2 → GtzWeightedAt m r μ) :
    ∀ n, GtzWeightedAt n r μ := by
  intro n a w hframe
  obtain ⟨m, hm, ι, w', hf'⟩ := exists_reduced_weighted_frame n r a w hframe
  obtain ⟨I', hI'card, hI'bound⟩ := hsmall m hm (a ∘ ι) w' hf'
  refine ⟨I'.map ι, by simp [hI'card], ?_⟩
  intro x
  have h := hI'bound x
  simpa [Finset.sum_map, Function.comp] using h

end GtzCjs
