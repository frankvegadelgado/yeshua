module

public import Mathlib

@[expose] public section

/-!
# Greedy covering against a fractional cover (Proposition `average`)

Let `x / α` be a fractional cover of the groups of demands by the candidates, of total cost at
most `F`. Taking repeatedly a candidate that serves the largest number of remaining groups covers
`h` groups with at most `Φ(h)` candidates, where `Φ(h) = h` for `h ≤ F` and
`Φ(h) = F (1 + ln (h / F))` for `h > F` (`greedy_fractional`). With `m ≤ b R τ` groups and
`F = τ b / (b - 1)` this is at most `τ (b / (b - 1)) (1 + ln ((b - 1) R))` (`average_bound`).
The bound `Ψ(u) ≤ ln u + ln (2 + ln u) + 3` of the paper is `psi_asym`.
-/

open Finset

namespace Mwds

/-- The function `Φ` of the proof of Proposition `average`. -/
noncomputable def Phi (F h : ℝ) : ℝ := if h ≤ F then h else F * (1 + Real.log (h / F))

theorem phi_gap (F h h' : ℝ) (hF : 0 < F) (hh' : 0 ≤ h') (hle : h' ≤ h) (hh : 0 < h) :
    (h - h') * min 1 (F / h) ≤ Phi F h - Phi F h' := by
  unfold Phi
  by_cases h1 : h ≤ F
  · have h2 : h' ≤ F := hle.trans h1
    rw [if_pos h1, if_pos h2]
    have : 1 ≤ F / h := by rw [le_div_iff₀ hh]; linarith
    rw [min_eq_left this]; linarith
  · push Not at h1
    have hmin : min 1 (F / h) = F / h := min_eq_right (by rw [div_le_one hh]; linarith)
    rw [if_neg (not_le.mpr h1), hmin]
    by_cases h2 : h' ≤ F
    · rw [if_pos h2]
      have hlog : 1 - F / h ≤ Real.log (h / F) := by
        have := Real.one_sub_inv_le_log_of_pos (div_pos hh hF)
        rwa [inv_div] at this
      set u := F / h with hu
      have hhu : h * u = F := by rw [hu]; field_simp
      have hu1 : u ≤ 1 := by rw [hu, div_le_one hh]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hlog hF.le, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hu1)]
    · push Not at h2
      rw [if_neg (not_le.mpr h2)]
      have hh'0 : 0 < h' := hF.trans h2
      have hlog : 1 - h' / h ≤ Real.log h - Real.log h' := by
        have := Real.log_le_sub_one_of_pos (div_pos hh'0 hh)
        rw [Real.log_div hh'0.ne' hh.ne'] at this
        linarith
      rw [Real.log_div hh.ne' hF.ne', Real.log_div hh'0.ne' hF.ne']
      have : (h - h') * (F / h) = F * (1 - h' / h) := by field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hlog hF.le]

theorem phi_mono (F h h2 : ℝ) (hF : 0 < F) (h0 : 0 ≤ h) (hle : h ≤ h2) : Phi F h ≤ Phi F h2 := by
  rcases h0.eq_or_lt with rfl | hpos
  · have : (0 : ℝ) ≤ Phi F h2 := by
      unfold Phi
      split_ifs with hh
      · exact le_trans le_rfl (by linarith)
      · have : 1 ≤ h2 / F := by rw [le_div_iff₀ hF]; push Not at hh; linarith
        have := Real.log_nonneg this
        positivity
    have h0' : Phi F 0 = 0 := by unfold Phi; rw [if_pos hF.le]
    rw [h0']; exact this
  · have := phi_gap F h2 h hF h0 hle (hpos.trans_le hle)
    have hm : 0 ≤ min 1 (F / h2) := le_min zero_le_one (div_nonneg hF.le (hpos.trans_le hle).le)
    nlinarith [mul_nonneg (sub_nonneg.2 hle) hm]

theorem phi_le_logplus (F h : ℝ) (hF : 0 < F) (h0 : 0 ≤ h) :
    Phi F h ≤ F * (1 + max 0 (Real.log (h / F))) := by
  unfold Phi
  split_ifs with hh
  · have : 0 ≤ max 0 (Real.log (h / F)) := le_max_left _ _
    nlinarith
  · have : Real.log (h / F) ≤ max 0 (Real.log (h / F)) := le_max_right _ _
    nlinarith

theorem phi_eq_of_ge (F h : ℝ) (hF : 0 < F) (hh : F ≤ h) :
    Phi F h = F * (1 + Real.log (h / F)) := by
  unfold Phi
  split_ifs with h1
  · have : h = F := le_antisymm h1 hh
    subst this
    rw [div_self hF.ne', Real.log_one]; ring
  · rfl

theorem phi_zero (F : ℝ) (hF : 0 < F) : Phi F 0 = 0 := by unfold Phi; rw [if_pos hF.le]

variable {G A : Type*} [DecidableEq G] [DecidableEq A] [Fintype A]

/-- Greedy covering. If every group of `R` is covered with total weight at least `1` by the
weights `y`, whose sum is at most `F`, then at most `Φ(|R|)` candidates cover `R`. -/
theorem greedy_fractional (cov : A → Finset G) (y : A → ℝ) (hy : ∀ a, 0 ≤ y a) {F : ℝ}
    (hF : 0 < F) (hsum : ∑ a, y a ≤ F) :
    ∀ n : ℕ, ∀ R : Finset G, R.card = n → (∀ g ∈ R, 1 ≤ ∑ a with g ∈ cov a, y a) →
      ∃ T : Finset A, R ⊆ T.biUnion cov ∧ (T.card : ℝ) ≤ Phi F R.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R hRn hcov
    by_cases hR : R = ∅
    · subst hR
      exact ⟨∅, by simp, by simp [phi_zero F hF]⟩
    obtain ⟨g0, hg0⟩ := Finset.nonempty_iff_ne_empty.mpr hR
    have hRpos : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr ⟨g0, hg0⟩
    set c : A → ℕ := fun a => (R.filter (fun g => g ∈ cov a)).card with hc
    have hA : Nonempty A := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := hcov g0 hg0
      simp at this
      linarith
    obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image (univ : Finset A) c ⟨hA.some, mem_univ _⟩
    -- double counting
    have hdc : (R.card : ℝ) ≤ ∑ a, y a * c a := by
      calc (R.card : ℝ) = ∑ g ∈ R, (1 : ℝ) := by simp
        _ ≤ ∑ g ∈ R, ∑ a with g ∈ cov a, y a := sum_le_sum hcov
        _ = ∑ g ∈ R, ∑ a, if g ∈ cov a then y a else 0 := by
            refine sum_congr rfl fun g _ => ?_
            rw [sum_filter]
        _ = ∑ a, ∑ g ∈ R, if g ∈ cov a then y a else 0 := sum_comm
        _ = ∑ a, y a * c a := by
            refine sum_congr rfl fun a _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hmax : ∑ a, y a * c a ≤ (∑ a, y a) * c a0 := by
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast ha0 a (mem_univ a)) (hy a)
    have hc0 : (R.card : ℝ) ≤ F * c a0 := by
      have : (∑ a, y a) * c a0 ≤ F * c a0 := mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)
      linarith
    have hc1 : 1 ≤ c a0 := by
      by_contra h0
      have : c a0 = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero] at hc0
      linarith
    set R' := R.filter (fun g => g ∉ cov a0) with hR'
    have hcard : R'.card + c a0 = R.card := by
      rw [hR', hc]
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not (s := R) (fun g => g ∈ cov a0)
    have hlt : R'.card < n := by omega
    obtain ⟨T', hT'cov, hT'card⟩ := ih R'.card hlt R' rfl (fun g hg => hcov g (mem_filter.mp hg).1)
    refine ⟨insert a0 T', ?_, ?_⟩
    · intro g hg
      by_cases hga : g ∈ cov a0
      · exact mem_biUnion.mpr ⟨a0, mem_insert_self _ _, hga⟩
      · have := hT'cov (mem_filter.mpr ⟨hg, hga⟩)
        obtain ⟨a, ha, hga'⟩ := mem_biUnion.mp this
        exact mem_biUnion.mpr ⟨a, mem_insert_of_mem ha, hga'⟩
    · have hgap := phi_gap F R.card R'.card hF (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : R'.card ≤ R.card)) hRpos
      have hsub : ((R.card : ℝ) - R'.card) = c a0 := by
        have : (R'.card : ℝ) + c a0 = R.card := by exact_mod_cast hcard
        linarith
      rw [hsub] at hgap
      have hone : 1 ≤ (c a0 : ℝ) * min 1 (F / R.card) := by
        rcases le_total 1 (F / R.card) with h | h
        · rw [min_eq_left h]; simpa using hc1
        · rw [min_eq_right h]
          have : (R.card : ℝ) ≤ F * c a0 := hc0
          rw [mul_div_assoc', le_div_iff₀ hRpos]
          linarith
      have hins : ((insert a0 T').card : ℝ) ≤ T'.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      linarith

/-- Proposition `average`, first part, for all groups of a universe `Q`. -/
theorem greedy_fractional_univ (cov : A → Finset G) (y : A → ℝ) (hy : ∀ a, 0 ≤ y a) {F : ℝ}
    (hF : 0 < F) (hsum : ∑ a, y a ≤ F) (Q : Finset G)
    (hcov : ∀ g ∈ Q, 1 ≤ ∑ a with g ∈ cov a, y a) :
    ∃ T : Finset A, Q ⊆ T.biUnion cov ∧
      (T.card : ℝ) ≤ F * (1 + max 0 (Real.log (Q.card / F))) := by
  obtain ⟨T, h1, h2⟩ := greedy_fractional cov y hy hF hsum Q.card Q rfl hcov
  exact ⟨T, h1, h2.trans (phi_le_logplus F _ hF (Nat.cast_nonneg _))⟩

/-- Proposition `average`: with `m ≤ b R τ` groups, `R ≥ 1` and a fractional cover of cost at most
`τ b / (b - 1)`, at most `τ (b / (b - 1)) (1 + ln ((b - 1) R))` candidates cover all groups. -/
theorem average_bound (cov : A → Finset G) (y : A → ℝ) (hy : ∀ a, 0 ≤ y a) {b τ R : ℝ}
    (hb : 2 ≤ b) (hτ : 0 < τ) (hR : 1 ≤ R) (hsum : ∑ a, y a ≤ τ * b / (b - 1)) (Q : Finset G)
    (hm : (Q.card : ℝ) ≤ b * R * τ) (hcov : ∀ g ∈ Q, 1 ≤ ∑ a with g ∈ cov a, y a) :
    ∃ T : Finset A, Q ⊆ T.biUnion cov ∧
      (T.card : ℝ) ≤ τ * (b / (b - 1)) * (1 + Real.log ((b - 1) * R)) := by
  have hb1 : 0 < b - 1 := by linarith
  have hF : 0 < τ * b / (b - 1) := by positivity
  obtain ⟨T, h1, h2⟩ := greedy_fractional cov y hy hF hsum Q.card Q rfl hcov
  refine ⟨T, h1, h2.trans ?_⟩
  have hFle : τ * b / (b - 1) ≤ b * R * τ := by
    rw [div_le_iff₀ hb1]
    nlinarith [mul_pos hτ (by linarith : (0 : ℝ) < b), mul_nonneg (mul_pos hτ (by linarith : (0 : ℝ) < b)).le (sub_nonneg.2 hR),
      mul_pos hτ (by linarith : (0 : ℝ) < b - 1), mul_nonneg (mul_pos hτ (by linarith : (0 : ℝ) < b)).le (by linarith : (0 : ℝ) ≤ b - 2)]
  have hmono := phi_mono (τ * b / (b - 1)) Q.card (b * R * τ) hF (Nat.cast_nonneg _) hm
  refine hmono.trans (le_of_eq ?_)
  rw [phi_eq_of_ge _ _ hF hFle]
  have : b * R * τ / (τ * b / (b - 1)) = (b - 1) * R := by
    field_simp
  rw [this]
  ring


/-- The estimate `(1 + 1/k) (1 + ln (k u)) ≤ ln u + ln (2 + ln u) + 3` for `1 + ln u ≤ k ≤ 2 + ln u`
(equation `colorasym`, with `k = b - 1`). -/
theorem psi_asym (u k : ℝ) (hu : 1 ≤ u) (hk1 : 1 + Real.log u ≤ k) (hk2 : k ≤ 2 + Real.log u) :
    (1 + 1 / k) * (1 + Real.log (k * u)) ≤ Real.log u + Real.log (2 + Real.log u) + 3 := by
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have hkpos : 0 < k := by linarith
  have hlogk : Real.log k ≤ Real.log (2 + Real.log u) := Real.log_le_log hkpos hk2
  have hlk : Real.log k ≤ k - 1 := by
    have := Real.log_le_sub_one_of_pos hkpos
    linarith
  rw [Real.log_mul hkpos.ne' (by linarith : u ≠ 0)]
  have h1 : (1 + Real.log u) / k ≤ 1 := by rw [div_le_one hkpos]; exact hk1
  have h2 : Real.log k / k ≤ 1 := by rw [div_le_one hkpos]; linarith
  have : (1 + 1 / k) * (1 + (Real.log k + Real.log u)) =
      (1 + (Real.log k + Real.log u)) + (1 + Real.log u) / k + Real.log k / k := by
    field_simp
    ring
  rw [this]
  linarith

end Mwds
