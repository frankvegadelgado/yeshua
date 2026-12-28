module

public import Mathlib

@[expose] public section

/-!
# Greedy hitting sets

Let `ys` be a finite family of demands, each demand `y` having a set `N y ⊆ U` of exactly `r`
points. Choosing at each step a point that lies in the largest number of the remaining demands
leaves at most `|ys| (1 - r/|U|)^t` demands after `t` steps (`greedy_cover`). For `|U| = q^3`,
`r = q^2` and fewer than `e^q` demands, `q^2` points meet every demand (`greedy_q`). This is the
greedy step of the proof of Proposition `randomcert` of the paper.
-/

open Finset

namespace Mwds

section Greedy

variable {X Y : Type*} [DecidableEq X]

/-- Some point lies in at least a `r/|U|` fraction of the demands. -/
theorem exists_popular (ys : Finset Y) (N : Y → Finset X) (U : Finset X) (r : ℕ)
    (hN : ∀ y ∈ ys, N y ⊆ U ∧ (N y).card = r) (hU : U.Nonempty) :
    ∃ x ∈ U, (r : ℝ) * ys.card / U.card ≤ #{y ∈ ys | x ∈ N y} := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ x ∈ U, #{y ∈ ys | x ∈ N y} = ∑ y ∈ ys, (N y).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hN y hy).1 h, h⟩⟩
  have hsum' : ∑ y ∈ ys, (N y).card = r * ys.card := by
    rw [sum_congr rfl fun y hy => (hN y hy).2]
    simp [mul_comm]
  have hm : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hlt : ∑ x ∈ U, (#{y ∈ ys | x ∈ N y} : ℝ) < ∑ x ∈ U, (r : ℝ) * ys.card / U.card :=
    sum_lt_sum_of_nonempty hU fun x hx => hcon x hx
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne'] at hlt
  have : ((∑ x ∈ U, #{y ∈ ys | x ∈ N y} : ℕ) : ℝ) = ((r * ys.card : ℕ) : ℝ) := by
    rw [hsum, hsum']
  push_cast at this
  linarith

theorem greedy_cover (ys : Finset Y) (N : Y → Finset X) (U : Finset X) (r : ℕ)
    (hN : ∀ y ∈ ys, N y ⊆ U ∧ (N y).card = r) (hr : r ≤ U.card) (hU : U.Nonempty) :
    ∀ t : ℕ, ∃ T ⊆ U, T.card ≤ t ∧
      (#{y ∈ ys | Disjoint T (N y)} : ℝ) ≤ ys.card * (1 - (r : ℝ) / U.card) ^ t := by
  have hm : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hq : (0 : ℝ) ≤ 1 - (r : ℝ) / U.card := by
    rw [sub_nonneg, div_le_one hm]
    exact_mod_cast hr
  intro t
  induction t with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨T, hTU, hTc, hT⟩ := ih
    obtain ⟨x, hxU, hx⟩ := exists_popular (ys.filter fun y => Disjoint T (N y)) N U r
      (fun y hy => hN y (mem_filter.mp hy).1) hU
    refine ⟨insert x T, insert_subset hxU hTU, ?_, ?_⟩
    · exact (card_insert_le _ _).trans (by omega)
    · set c : ℕ := #{y ∈ ys | Disjoint T (N y)} with hc
      have hsub : ys.filter (fun y => Disjoint (insert x T) (N y)) =
          (ys.filter fun y => Disjoint T (N y)).filter fun y => x ∉ N y := by
        ext y
        simp only [mem_filter, disjoint_insert_left]
        tauto
      have hsplit := card_filter_add_card_filter_not (s := ys.filter fun y => Disjoint T (N y))
        (fun y => x ∈ N y)
      have hcnt : #{y ∈ ys.filter (fun y => Disjoint T (N y)) | x ∈ N y} =
          #{y ∈ ys | Disjoint T (N y) ∧ x ∈ N y} := by
        congr 1
        ext y
        simp only [mem_filter]
        tauto
      have hx' : (r : ℝ) * c / U.card ≤ #{y ∈ ys.filter (fun y => Disjoint T (N y)) | x ∈ N y} := by
        simpa [hc] using hx
      have hrem : (#{y ∈ ys | Disjoint (insert x T) (N y)} : ℝ) ≤ c * (1 - (r : ℝ) / U.card) := by
        rw [hsub]
        have : ((#{y ∈ ys.filter (fun y => Disjoint T (N y)) | x ∉ N y} : ℕ) : ℝ)
            = c - #{y ∈ ys.filter (fun y => Disjoint T (N y)) | x ∈ N y} := by
          have h' := hsplit
          have : c = #{y ∈ ys.filter (fun y => Disjoint T (N y)) | x ∈ N y}
              + #{y ∈ ys.filter (fun y => Disjoint T (N y)) | x ∉ N y} := by
            rw [hc]; exact h'.symm
          rw [this]; push_cast; ring
        rw [this]
        have : (c : ℝ) * (1 - (r : ℝ) / U.card) = c - (r : ℝ) * c / U.card := by ring
        rw [this]
        linarith
      calc (#{y ∈ ys | Disjoint (insert x T) (N y)} : ℝ) ≤ c * (1 - (r : ℝ) / U.card) := hrem
        _ ≤ ys.card * (1 - (r : ℝ) / U.card) ^ t * (1 - (r : ℝ) / U.card) :=
            mul_le_mul_of_nonneg_right hT hq
        _ = ys.card * (1 - (r : ℝ) / U.card) ^ (t + 1) := by ring

/-- If fewer than one demand remains, some set of `t` points meets all demands. -/
theorem greedy_hits (ys : Finset Y) (N : Y → Finset X) (U : Finset X) (r : ℕ)
    (hN : ∀ y ∈ ys, N y ⊆ U ∧ (N y).card = r) (hr : r ≤ U.card) (hU : U.Nonempty) (t : ℕ)
    (hlt : (ys.card : ℝ) * (1 - (r : ℝ) / U.card) ^ t < 1) :
    ∃ T ⊆ U, T.card ≤ t ∧ ∀ y ∈ ys, ¬ Disjoint T (N y) := by
  obtain ⟨T, hTU, hTc, hT⟩ := greedy_cover ys N U r hN hr hU t
  refine ⟨T, hTU, hTc, ?_⟩
  have h0 : #{y ∈ ys | Disjoint T (N y)} = 0 := by
    have : (#{y ∈ ys | Disjoint T (N y)} : ℝ) < 1 := lt_of_le_of_lt hT hlt
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  exact fun y hy => h0 hy

/-- `(1 - 1/q)^(q^2) ≤ e^(-q)` for `q ≥ 1`. -/
theorem pow_le_exp (q : ℕ) (hq : 1 ≤ q) :
    (1 - 1 / (q : ℝ)) ^ (q ^ 2) ≤ Real.exp (-(q : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one hq0]; exact_mod_cast hq
  have h2 : 1 - 1 / (q : ℝ) ≤ Real.exp (-(1 / (q : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (q : ℝ)))
    linarith
  calc (1 - 1 / (q : ℝ)) ^ (q ^ 2) ≤ (Real.exp (-(1 / (q : ℝ)))) ^ (q ^ 2) :=
        pow_le_pow_left₀ h1 h2 _
    _ = Real.exp (-(q : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp

/-- For `|U| = q^3`, demands of `q^2` points each and fewer than `e^q` demands, some `q^2` points
meet every demand. -/
theorem greedy_q (q : ℕ) (hq : 2 ≤ q) (ys : Finset Y) (N : Y → Finset X) (U : Finset X)
    (hU : U.card = q ^ 3) (hN : ∀ y ∈ ys, N y ⊆ U ∧ (N y).card = q ^ 2)
    (hys : (ys.card : ℝ) < Real.exp q) :
    ∃ T ⊆ U, T.card ≤ q ^ 2 ∧ ∀ y ∈ ys, ¬ Disjoint T (N y) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hUne : U.Nonempty := by
    rw [← card_pos, hU]; positivity
  have hr : q ^ 2 ≤ U.card := by
    rw [hU]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hratio : ((q ^ 2 : ℕ) : ℝ) / U.card = 1 / (q : ℝ) := by
    rw [hU]; push_cast; field_simp
  refine greedy_hits ys N U (q ^ 2) hN hr hUne (q ^ 2) ?_
  rw [hratio]
  have h1 := pow_le_exp q (by omega)
  have hexp : Real.exp (-(q : ℝ)) * Real.exp q = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-(q : ℝ)) := Real.exp_pos _
  calc (ys.card : ℝ) * (1 - 1 / (q : ℝ)) ^ (q ^ 2)
      ≤ (ys.card : ℝ) * Real.exp (-(q : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ < Real.exp q * Real.exp (-(q : ℝ)) := mul_lt_mul_of_pos_right hys hpos
    _ = 1 := by rw [mul_comm]; exact hexp

end Greedy

end Mwds
