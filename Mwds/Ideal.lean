module

public import Mwds.Bonferroni

@[expose] public section

/-!
# The complete system of `r`-subsets

For a set `U` of `m` points, the demands are all `r`-subsets of `U`. A fixed `j`-subset `T` lies in
`choose (m - j) (r - j)` of them (`card_supersets`), and a fixed `K`-subset `Z` is missed by
`choose (m - K) r` of them (`card_disjoint`). Bonferroni's inequalities then bound the number of
missed subsets by the truncated alternating sums (`ideal_lower`, `ideal_upper`). These are the
exact probabilities that the random demands of the paper approximate.
-/

open Finset

namespace Mwds

section Ideal

variable {X : Type*} [DecidableEq X]

theorem card_supersets (U T : Finset X) (r : ℕ) (hT : T ⊆ U) (hj : T.card ≤ r) :
    #{y ∈ powersetCard r U | T ⊆ y} = (U.card - T.card).choose (r - T.card) := by
  rw [← card_sdiff_of_subset hT, ← card_powersetCard (r - T.card) (U \ T)]
  refine card_nbij' (fun y => y \ T) (fun z => z ∪ T) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_coe, mem_filter, mem_powersetCard] at hy ⊢
    obtain ⟨⟨hyU, hyc⟩, hTy⟩ := hy
    refine ⟨sdiff_subset_sdiff hyU le_rfl, ?_⟩
    rw [card_sdiff_of_subset hTy, hyc]
  · intro z hz
    simp only [mem_coe, mem_filter, mem_powersetCard] at hz ⊢
    obtain ⟨hzU, hzc⟩ := hz
    have hdis : Disjoint z T := by
      rw [disjoint_left]
      intro a haz haT
      exact (mem_sdiff.mp (hzU haz)).2 haT
    refine ⟨⟨union_subset (hzU.trans sdiff_subset) hT, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hdis, hzc]
    omega
  · intro y hy
    simp only [mem_coe, mem_filter, mem_powersetCard] at hy ⊢
    exact sdiff_union_of_subset hy.2
  · intro z hz
    simp only [mem_coe, mem_filter, mem_powersetCard] at hz ⊢
    have hdis : Disjoint z T := by
      rw [disjoint_left]
      intro a haz haT
      exact (mem_sdiff.mp (hz.1 haz)).2 haT
    exact union_sdiff_cancel_right hdis

theorem card_disjoint (U Z : Finset X) (r : ℕ) (hZ : Z ⊆ U) :
    #{y ∈ powersetCard r U | Disjoint Z y} = (U.card - Z.card).choose r := by
  rw [← card_sdiff_of_subset hZ, ← card_powersetCard r (U \ Z)]
  congr 1
  ext y
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3.symm⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨h1, h2⟩, h3.symm⟩

/-- The sum over the subsets of `Z` of the numbers of `r`-subsets containing them. -/
theorem sum_supersets (U Z : Finset X) (r j : ℕ) (hZ : Z ⊆ U) (hjr : j ≤ r) :
    ∑ T ∈ powersetCard j Z, cover (powersetCard r U) id T =
      Z.card.choose j * (U.card - j).choose (r - j) := by
  have : ∀ T ∈ powersetCard j Z, cover (powersetCard r U) id T = (U.card - j).choose (r - j) := by
    intro T hT
    obtain ⟨hTZ, hTc⟩ := mem_powersetCard.mp hT
    unfold cover
    simp only [id]
    rw [card_supersets U T r (hTZ.trans hZ) (by omega), hTc]
  rw [sum_congr rfl this, sum_const, card_powersetCard, smul_eq_mul]

theorem sum_eq_ideal (U Z : Finset X) (r s : ℕ) (hZ : Z ⊆ U) (hsr : s ≤ r) :
    (∑ j ∈ range (s + 1), (-1 : ℤ) ^ j *
        ∑ T ∈ powersetCard j Z, (cover (powersetCard r U) id T : ℤ)) =
      ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j *
        ((Z.card.choose j * (U.card - j).choose (r - j) : ℕ) : ℤ) := by
  refine sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := by have := mem_range.mp hj; omega
  have := sum_supersets U Z r j hZ hjr
  rw [show (∑ T ∈ powersetCard j Z, (cover (powersetCard r U) id T : ℤ)) =
      ((Z.card.choose j * (U.card - j).choose (r - j) : ℕ) : ℤ) by exact_mod_cast this]

/-- The truncated alternating sum at an odd index is a lower bound for the missed subsets. -/
theorem ideal_lower (U Z : Finset X) (r s : ℕ) (hZ : Z ⊆ U) (hs : Odd s) (hsr : s ≤ r) :
    (∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * ((Z.card.choose j * (U.card - j).choose (r - j) : ℕ) : ℤ))
      ≤ (((U.card - Z.card).choose r : ℕ) : ℤ) := by
  have h := bonferroni_count (powersetCard r U) id Z hs
  have h2 : #{y ∈ powersetCard r U | Disjoint Z (id y)} = (U.card - Z.card).choose r :=
    card_disjoint U Z r hZ
  rw [sum_eq_ideal U Z r s hZ hsr, h2] at h
  exact h

/-- The truncated alternating sum at an even index is an upper bound. -/
theorem ideal_upper (U Z : Finset X) (r s : ℕ) (hZ : Z ⊆ U) (hs : Even s) (hsr : s ≤ r) :
    (((U.card - Z.card).choose r : ℕ) : ℤ) ≤
      ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * ((Z.card.choose j * (U.card - j).choose (r - j) : ℕ) : ℤ) := by
  have h := bonferroni_count_even (powersetCard r U) id Z hs
  have h2 : #{y ∈ powersetCard r U | Disjoint Z (id y)} = (U.card - Z.card).choose r :=
    card_disjoint U Z r hZ
  rw [sum_eq_ideal U Z r s hZ hsr, h2] at h
  exact h

end Ideal

end Mwds
