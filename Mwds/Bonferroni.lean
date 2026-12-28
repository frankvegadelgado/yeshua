module

public import Mathlib

@[expose] public section

/-!
# An inclusion-exclusion lower bound for the size of a hitting set

Let `ys` be a finite family of demands, each demand `y` having a set `N y` of points. For a set `T`
of points let `cover ys N T` be the number of demands `y` with `T ⊆ N y`. For a set `Z` of points,
the number of demands missed by `Z` is bounded below by the alternating sum of the numbers
`cover ys N T` over the subsets `T` of `Z` with at most `s` points, `s` odd (`bonferroni_count`).

If the numbers `a j` bound `cover ys N T` from below for even `j` and from above for odd `j`, and the
sum of `(-1)^j * choose K j * a j` is positive, then every set of at most `K` points misses a demand
(`exists_uncovered`). This is the argument of the inclusion-exclusion bound of the paper.
-/

open Finset

namespace Mwds

section Bonferroni

variable {X Y : Type*} [DecidableEq X]

/-- The number of demands `y` of `ys` with `T ⊆ N y`. -/
def cover (ys : Finset Y) (N : Y → Finset X) (T : Finset X) : ℕ := #{y ∈ ys | T ⊆ N y}

/-- A truncated alternating sum of binomial coefficients, ending at an odd index, is at most `1`
when `A` is empty and at most `0` otherwise. -/
theorem alt_choose_le (A : Finset X) {s : ℕ} (hs : Odd s) :
    (∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * (A.card.choose j : ℤ)) ≤ if A = ∅ then 1 else 0 := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    subst hA
    rw [if_pos rfl, sum_range_succ']
    have : ∀ j ∈ range s, (-1 : ℤ) ^ (j + 1) * ((∅ : Finset X).card.choose (j + 1) : ℤ) = 0 := by
      intro j _
      simp
    rw [sum_eq_zero this]
    simp
  · have hne : A ≠ ∅ := by
      intro h
      subst h
      simp at hpos
    rw [if_neg hne]
    obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by omega⟩
    rw [hn, Int.alternating_sum_range_choose_eq_choose, hs.neg_one_pow]
    have : (0 : ℤ) ≤ (n.choose s : ℤ) := Int.natCast_nonneg _
    linarith

/-- The truncation of the alternating sum at an even index is at least `1` for the empty set and at
least `0` otherwise. -/
theorem alt_choose_ge (A : Finset X) {s : ℕ} (hs : Even s) :
    (if A = ∅ then 1 else 0) ≤ ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * (A.card.choose j : ℤ) := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    subst hA
    rw [if_pos rfl, sum_range_succ']
    have : ∀ j ∈ range s, (-1 : ℤ) ^ (j + 1) * ((∅ : Finset X).card.choose (j + 1) : ℤ) = 0 := by
      intro j _
      simp
    rw [sum_eq_zero this]
    simp
  · have hne : A ≠ ∅ := by
      intro h
      subst h
      simp at hpos
    rw [if_neg hne]
    obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by omega⟩
    rw [hn, Int.alternating_sum_range_choose_eq_choose, hs.neg_one_pow]
    have : (0 : ℤ) ≤ (n.choose s : ℤ) := Int.natCast_nonneg _
    linarith

/-- Double counting: the pairs `(T, y)` with `T ⊆ Z`, `|T| = j` and `T ⊆ N y`. -/
theorem sum_cover_eq (ys : Finset Y) (N : Y → Finset X) (Z : Finset X) (j : ℕ) :
    ∑ T ∈ powersetCard j Z, cover ys N T = ∑ y ∈ ys, (Z ∩ N y).card.choose j := by
  have h : ∀ y, #{T ∈ powersetCard j Z | T ⊆ N y} = (Z ∩ N y).card.choose j := by
    intro y
    have : {T ∈ powersetCard j Z | T ⊆ N y} = powersetCard j (Z ∩ N y) := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_inter_iff]
      tauto
    rw [this, card_powersetCard]
  unfold cover
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← h y, card_filter]

/-- Bonferroni's inequality for the number of demands missed by `Z`, `s` odd. -/
theorem bonferroni_count (ys : Finset Y) (N : Y → Finset X) (Z : Finset X) {s : ℕ} (hs : Odd s) :
    (∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * ∑ T ∈ powersetCard j Z, (cover ys N T : ℤ)) ≤
      #{y ∈ ys | Disjoint Z (N y)} := by
  have h1 : ∀ j, (∑ T ∈ powersetCard j Z, (cover ys N T : ℤ)) =
      ∑ y ∈ ys, ((Z ∩ N y).card.choose j : ℤ) := by
    intro j
    exact_mod_cast sum_cover_eq ys N Z j
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  calc ∑ y ∈ ys, ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * ((Z ∩ N y).card.choose j : ℤ)
      ≤ ∑ y ∈ ys, (if Z ∩ N y = ∅ then (1 : ℤ) else 0) :=
        sum_le_sum fun y _ => alt_choose_le (Z ∩ N y) hs
    _ = #{y ∈ ys | Disjoint Z (N y)} := by
        rw [card_filter]
        push_cast
        refine sum_congr rfl fun y _ => ?_
        simp only [disjoint_iff_inter_eq_empty]

/-- Bonferroni's inequality from above, `s` even. -/
theorem bonferroni_count_even (ys : Finset Y) (N : Y → Finset X) (Z : Finset X) {s : ℕ}
    (hs : Even s) :
    #{y ∈ ys | Disjoint Z (N y)} ≤
      (∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * ∑ T ∈ powersetCard j Z, (cover ys N T : ℤ)) := by
  have h1 : ∀ j, (∑ T ∈ powersetCard j Z, (cover ys N T : ℤ)) =
      ∑ y ∈ ys, ((Z ∩ N y).card.choose j : ℤ) := by
    intro j
    exact_mod_cast sum_cover_eq ys N Z j
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  calc (#{y ∈ ys | Disjoint Z (N y)} : ℤ) = ∑ y ∈ ys, (if Z ∩ N y = ∅ then (1 : ℤ) else 0) := by
        rw [card_filter]
        push_cast
        refine sum_congr rfl fun y _ => ?_
        simp only [disjoint_iff_inter_eq_empty]
    _ ≤ ∑ y ∈ ys, ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * ((Z ∩ N y).card.choose j : ℤ) :=
        sum_le_sum fun y _ => alt_choose_ge (Z ∩ N y) hs

/-- If the alternating sum of the bounds is positive, every set of `K` points of `U` misses a
demand. The bounds are needed only for the subsets of `U`. -/
theorem exists_uncovered (ys : Finset Y) (N : Y → Finset X) (U : Finset X) (K s : ℕ) (hs : Odd s)
    (a : ℕ → ℤ)
    (heven : ∀ j ≤ s, Even j → ∀ T ⊆ U, T.card = j → a j ≤ cover ys N T)
    (hodd : ∀ j ≤ s, Odd j → ∀ T ⊆ U, T.card = j → (cover ys N T : ℤ) ≤ a j)
    (hpos : 0 < ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * (K.choose j : ℤ) * a j)
    (Z : Finset X) (hZU : Z ⊆ U) (hZ : Z.card = K) : ∃ y ∈ ys, Disjoint Z (N y) := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hempty : #{y ∈ ys | Disjoint Z (N y)} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun y hy => hcon y hy
  have hb := bonferroni_count ys N Z hs
  rw [hempty] at hb
  have hterm : ∀ j ∈ range (s + 1), (-1 : ℤ) ^ j * (K.choose j : ℤ) * a j ≤
      (-1 : ℤ) ^ j * ∑ T ∈ powersetCard j Z, (cover ys N T : ℤ) := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcard : (powersetCard j Z).card = K.choose j := by rw [card_powersetCard, hZ]
    rcases Nat.even_or_odd j with he | ho
    · rw [he.neg_one_pow, one_mul, one_mul]
      have : ∑ T ∈ powersetCard j Z, a j ≤ ∑ T ∈ powersetCard j Z, (cover ys N T : ℤ) :=
        sum_le_sum fun T hT => heven j hjs he T
          ((mem_powersetCard.mp hT).1.trans hZU) (mem_powersetCard.mp hT).2
      rw [sum_const, hcard] at this
      simpa using this
    · rw [ho.neg_one_pow]
      have : ∑ T ∈ powersetCard j Z, (cover ys N T : ℤ) ≤ ∑ T ∈ powersetCard j Z, a j :=
        sum_le_sum fun T hT => hodd j hjs ho T
          ((mem_powersetCard.mp hT).1.trans hZU) (mem_powersetCard.mp hT).2
      rw [sum_const, hcard] at this
      simp only [nsmul_eq_mul] at this
      linarith
  have := sum_le_sum hterm
  push_cast at hb
  linarith

/-- Every subset of `U` with at most `K` points misses a demand, when `K ≤ |U|`. -/
theorem exists_uncovered_le (ys : Finset Y) (N : Y → Finset X) (U : Finset X) (K s : ℕ)
    (hs : Odd s) (a : ℕ → ℤ)
    (heven : ∀ j ≤ s, Even j → ∀ T ⊆ U, T.card = j → a j ≤ cover ys N T)
    (hodd : ∀ j ≤ s, Odd j → ∀ T ⊆ U, T.card = j → (cover ys N T : ℤ) ≤ a j)
    (hpos : 0 < ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * (K.choose j : ℤ) * a j)
    (hK : K ≤ U.card) (Z : Finset X) (hZU : Z ⊆ U) (hZ : Z.card ≤ K) :
    ∃ y ∈ ys, Disjoint Z (N y) := by
  obtain ⟨W, hZW, hWU, hW⟩ := Finset.exists_subsuperset_card_eq hZU hZ hK
  obtain ⟨y, hy, hd⟩ := exists_uncovered ys N U K s hs a heven hodd hpos W hWU hW
  exact ⟨y, hy, hd.mono_left hZW⟩

/-- The real-valued version of `exists_uncovered_le`. -/
theorem exists_uncovered_le_real (ys : Finset Y) (N : Y → Finset X) (U : Finset X) (K s : ℕ)
    (hs : Odd s) (a : ℕ → ℝ)
    (heven : ∀ j ≤ s, Even j → ∀ T ⊆ U, T.card = j → a j ≤ cover ys N T)
    (hodd : ∀ j ≤ s, Odd j → ∀ T ⊆ U, T.card = j → (cover ys N T : ℝ) ≤ a j)
    (hpos : 0 < ∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * a j)
    (hK : K ≤ U.card) (Z : Finset X) (hZU : Z ⊆ U) (hZ : Z.card ≤ K) :
    ∃ y ∈ ys, Disjoint Z (N y) := by
  obtain ⟨W, hZW, hWU, hW⟩ := Finset.exists_subsuperset_card_eq hZU hZ hK
  suffices ∃ y ∈ ys, Disjoint W (N y) by
    obtain ⟨y, hy, hd⟩ := this
    exact ⟨y, hy, hd.mono_left hZW⟩
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hempty : #{y ∈ ys | Disjoint W (N y)} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun y hy => hcon y hy
  have hb0 := bonferroni_count ys N W hs
  rw [hempty] at hb0
  have hb : (∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j W, (cover ys N T : ℝ)) ≤ 0 := by
    exact_mod_cast hb0
  have hterm : ∀ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * a j ≤
      (-1 : ℝ) ^ j * ∑ T ∈ powersetCard j W, (cover ys N T : ℝ) := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcard : (powersetCard j W).card = K.choose j := by rw [card_powersetCard, hW]
    rcases Nat.even_or_odd j with he | ho
    · rw [he.neg_one_pow, one_mul, one_mul]
      have : ∑ T ∈ powersetCard j W, a j ≤ ∑ T ∈ powersetCard j W, (cover ys N T : ℝ) :=
        sum_le_sum fun T hT => heven j hjs he T
          ((mem_powersetCard.mp hT).1.trans hWU) (mem_powersetCard.mp hT).2
      rw [sum_const, hcard] at this
      simpa using this
    · rw [ho.neg_one_pow]
      have : ∑ T ∈ powersetCard j W, (cover ys N T : ℝ) ≤ ∑ T ∈ powersetCard j W, a j :=
        sum_le_sum fun T hT => hodd j hjs ho T
          ((mem_powersetCard.mp hT).1.trans hWU) (mem_powersetCard.mp hT).2
      rw [sum_const, hcard] at this
      simp only [nsmul_eq_mul] at this
      linarith
  have := sum_le_sum hterm
  linarith

end Bonferroni

end Mwds
