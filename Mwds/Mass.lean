module

public import Mathlib

@[expose] public section

/-!
# Partition by losses of fractional mass (Lemma `mass`)

Rows `0, …, n - 1` have candidate sets `A t`, with `A n = ∅`, and every row has fractional mass
`x(A t) ≥ 1`. The charge of the transition from `t` to `t + 1` is `c t = x(A t \ A (t + 1))`.
The total charge is `W = ∑ x_a ℓ_a`, where `ℓ_a` is the number of positions `t` with
`a ∈ A t` and `a ∉ A (t + 1)`, i.e. the number of maximal runs of `a` (`charge_total`).

`mass_numeric` cuts the rows into consecutive blocks `[start, e]` whose internal charge is at
most `θ = 1/b` and such that every block except the last has charge, including its outgoing
transition, larger than `θ`; the number of blocks is at most `W / θ`. `block_mass` shows that the
common intersection of a block with internal charge at most `θ` has mass at least `1 - θ`.
-/

open Finset

namespace Mwds

/-- The first row of the block ending at `e`, when the blocks of `E` partition the rows from `i`. -/
def bstart (i : ℕ) (E : Finset ℕ) (e : ℕ) : ℕ :=
  max i ((E.filter (· < e)).sup fun t => t + 1)

theorem mass_numeric (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hn : 0 < n) (hlast : 1 ≤ c (n - 1)) :
    ∀ k : ℕ, ∀ i : ℕ, n - i = k + 1 → i < n →
      ∃ E : Finset ℕ, E ⊆ Ico i n ∧ n - 1 ∈ E ∧
        (∀ e ∈ E, ∑ t ∈ Ico (bstart i E e) e, c t ≤ θ ∧
          (e + 1 < n → θ < ∑ t ∈ Icc (bstart i E e) e, c t)) ∧
        (E.card : ℝ) * θ ≤ ∑ t ∈ Ico i n, c t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hk hi
    set S := (Icc i (n - 1)).filter (fun j => ∑ t ∈ Ico i j, c t ≤ θ) with hS
    have hiS : i ∈ S := by
      rw [hS, mem_filter, mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, by simpa using hθ.le⟩
    have hne : S.Nonempty := ⟨i, hiS⟩
    set j := S.max' hne with hj
    have hjS : j ∈ S := S.max'_mem hne
    have hjI := (mem_filter.mp hjS).1
    have hjθ := (mem_filter.mp hjS).2
    rw [mem_Icc] at hjI
    by_cases hjn : j = n - 1
    · refine ⟨{n - 1}, ?_, mem_singleton_self _, ?_, ?_⟩
      · intro e he
        rw [mem_singleton] at he
        rw [he]
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro e he
        rw [mem_singleton] at he
        rw [he]
        have hb : bstart i {n - 1} (n - 1) = i := by
          unfold bstart
          have : ({n - 1} : Finset ℕ).filter (· < n - 1) = ∅ := by
            ext a; simp
            intro h; omega
          rw [this]; simp
        rw [hb]
        refine ⟨?_, fun h => by omega⟩
        rw [← hjn]; exact hjθ
      · have h1 : c (n - 1) ≤ ∑ t ∈ Ico i n, c t :=
          Finset.single_le_sum (fun t _ => hc t) (mem_Ico.mpr ⟨by omega, by omega⟩)
        simp only [card_singleton, Nat.cast_one, one_mul]
        linarith
    · have hjlt : j < n - 1 := by omega
      have hj1 : j + 1 ∈ Icc i (n - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hnotS : j + 1 ∉ S := by
        intro h
        have := S.le_max' _ h
        omega
      have hbig : θ < ∑ t ∈ Ico i (j + 1), c t := by
        by_contra hcon
        exact hnotS (mem_filter.mpr ⟨hj1, not_lt.mp hcon⟩)
      have hIcc : ∑ t ∈ Icc i j, c t = ∑ t ∈ Ico i (j + 1), c t := by
        congr 1
      obtain ⟨E', hE'sub, hE'n, hE'blk, hE'card⟩ :=
        ih (n - (j + 1) - 1) (by omega) (j + 1) (by omega) (by omega)
      have hjE' : j ∉ E' := by
        intro h
        have := mem_Ico.mp (hE'sub h)
        omega
      refine ⟨insert j E', ?_, mem_insert_of_mem hE'n, ?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with he1 | he'
        · rw [he1]; exact mem_Ico.mpr ⟨hjI.1, by omega⟩
        · have := mem_Ico.mp (hE'sub he')
          exact mem_Ico.mpr ⟨by omega, this.2⟩
      · intro e he
        rcases mem_insert.mp he with he1 | he'
        · rw [he1]
          have hb : bstart i (insert j E') j = i := by
            unfold bstart
            have : (insert j E').filter (· < j) = ∅ := by
              ext a
              simp only [mem_filter, mem_insert, notMem_empty, iff_false]
              rintro ⟨h | h, hlt⟩
              · omega
              · have := mem_Ico.mp (hE'sub h)
                omega
            rw [this]; simp
          rw [hb]
          refine ⟨hjθ, fun _ => ?_⟩
          rw [hIcc]; exact hbig
        · have hej : j < e := by have := mem_Ico.mp (hE'sub he'); omega
          have hb : bstart i (insert j E') e = bstart (j + 1) E' e := by
            unfold bstart
            rw [Finset.filter_insert, if_pos hej, Finset.sup_insert]
            have h1 : ((E'.filter (· < e)).sup fun t => t + 1) ≥ 0 := Nat.zero_le _
            omega
          rw [hb]
          exact hE'blk e he'
      · rw [card_insert_of_notMem hjE', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hsplit : ∑ t ∈ Ico i n, c t =
            ∑ t ∈ Ico i (j + 1), c t + ∑ t ∈ Ico (j + 1) n, c t :=
          (sum_Ico_consecutive c (by omega) (by omega)).symm
        linarith

/-- `x(A_s) ≤ x(I) + ∑ charges`, where `I` is the common intersection of `A s, …, A e`. -/
def Iblk {V : Type*} [DecidableEq V] (A : ℕ → Finset V) (s e : ℕ) : Finset V :=
  (A s).filter fun a => ∀ t ∈ Icc s e, a ∈ A t

theorem sum_union_le_nonneg {V : Type*} [DecidableEq V] (x : V → ℝ) (hx : ∀ a, 0 ≤ x a)
    (S T : Finset V) : ∑ a ∈ S ∪ T, x a ≤ ∑ a ∈ S, x a + ∑ a ∈ T, x a := by
  have := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := x)
  have h0 : 0 ≤ ∑ a ∈ S ∩ T, x a := sum_nonneg fun a _ => hx a
  linarith

theorem sum_biUnion_le_nonneg {V ι : Type*} [DecidableEq V] [DecidableEq ι] (x : V → ℝ)
    (hx : ∀ a, 0 ≤ x a) (s : Finset ι) (f : ι → Finset V) :
    ∑ a ∈ s.biUnion f, x a ≤ ∑ t ∈ s, ∑ a ∈ f t, x a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [biUnion_insert, sum_insert ht]
    exact (sum_union_le_nonneg x hx _ _).trans (add_le_add_right ih _)

theorem block_mass {V : Type*} [DecidableEq V] (x : V → ℝ) (hx : ∀ a, 0 ≤ x a)
    (A : ℕ → Finset V) (s e : ℕ) :
    ∑ a ∈ A s, x a ≤ ∑ a ∈ Iblk A s e, x a + ∑ t ∈ Ico s e, ∑ a ∈ A t \ A (t + 1), x a := by
  have hsub : A s ⊆ Iblk A s e ∪ (Ico s e).biUnion (fun t => A t \ A (t + 1)) := by
    intro a ha
    by_cases hall : ∀ t ∈ Icc s e, a ∈ A t
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha, hall⟩))
    · push Not at hall
      have hex : ∃ k, s ≤ k ∧ k ≤ e ∧ a ∉ A k := by
        obtain ⟨t, ht, hat⟩ := hall
        exact ⟨t, (mem_Icc.mp ht).1, (mem_Icc.mp ht).2, hat⟩
      set k := Nat.find hex with hk
      obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
      have hks : s < k := by
        rcases hk1.lt_or_eq with h | h
        · exact h
        · exfalso; rw [← h] at hk3; exact hk3 ha
      have hprev : a ∈ A (k - 1) := by
        by_contra hnot
        exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by omega, hnot⟩
      refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨k - 1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩))
      rw [mem_sdiff]
      refine ⟨hprev, ?_⟩
      have : k - 1 + 1 = k := by omega
      rw [this]; exact hk3
  calc ∑ a ∈ A s, x a ≤ ∑ a ∈ Iblk A s e ∪ (Ico s e).biUnion (fun t => A t \ A (t + 1)), x a :=
        sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hx a
    _ ≤ ∑ a ∈ Iblk A s e, x a + ∑ a ∈ (Ico s e).biUnion (fun t => A t \ A (t + 1)), x a :=
        sum_union_le_nonneg x hx _ _
    _ ≤ _ := add_le_add_right (sum_biUnion_le_nonneg x hx _ _) _

/-- The total charge is `∑ x_a ℓ_a`, with `ℓ_a` the number of ends of runs of `a`. -/
theorem charge_total {V : Type*} [DecidableEq V] [Fintype V] (x : V → ℝ) (A : ℕ → Finset V)
    (n : ℕ) :
    ∑ t ∈ range n, ∑ a ∈ A t \ A (t + 1), x a =
      ∑ a, x a * ((range n).filter fun t => a ∈ A t ∧ a ∉ A (t + 1)).card := by
  have : ∀ t, ∑ a ∈ A t \ A (t + 1), x a = ∑ a, if a ∈ A t ∧ a ∉ A (t + 1) then x a else 0 := by
    intro t
    rw [← sum_filter]
    congr 1
    ext a; simp
  simp_rw [this]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem bstart_le (E : Finset ℕ) (e : ℕ) : bstart 0 E e ≤ e := by
  unfold bstart
  refine max_le (Nat.zero_le _) (Finset.sup_le fun t ht => ?_)
  have := (mem_filter.mp ht).2
  omega

/-- Lemma `mass`, for one side: `m ≤ b W` groups, each with common mass at least `1 - 1/b`. -/
theorem mass_partition (b : ℝ) (hb : 2 ≤ b) {V : Type*} [DecidableEq V] (x : V → ℝ)
    (hx : ∀ a, 0 ≤ x a) (A : ℕ → Finset V) (n : ℕ) (hn : 0 < n) (hAn : A n = ∅)
    (hrow : ∀ t < n, 1 ≤ ∑ a ∈ A t, x a) :
    ∃ E : Finset ℕ, E ⊆ range n ∧ n - 1 ∈ E ∧
      (∀ e ∈ E, 1 - 1 / b ≤ ∑ a ∈ Iblk A (bstart 0 E e) e, x a) ∧
      (E.card : ℝ) ≤ b * ∑ t ∈ range n, ∑ a ∈ A t \ A (t + 1), x a := by
  have hb0 : 0 < b := by linarith
  have hθ : 0 < 1 / b := by positivity
  have hθ1 : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
  set c : ℕ → ℝ := fun t => ∑ a ∈ A t \ A (t + 1), x a with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => sum_nonneg fun a _ => hx a
  have hlast : 1 ≤ c (n - 1) := by
    have : A (n - 1 + 1) = ∅ := by rw [show n - 1 + 1 = n by omega]; exact hAn
    simp only [hc, this, sdiff_empty]
    exact hrow (n - 1) (by omega)
  obtain ⟨E, hEsub, hEn, hblk, hcard⟩ :=
    mass_numeric (1 / b) hθ hθ1 n c hc0 hn hlast (n - 1) 0 (by omega) hn
  refine ⟨E, ?_, hEn, ?_, ?_⟩
  · intro e he
    have := hEsub he
    rw [mem_Ico] at this
    exact mem_range.mpr this.2
  · intro e he
    have he' := mem_Ico.mp (hEsub he)
    have hs : bstart 0 E e < n := lt_of_le_of_lt (bstart_le E e) he'.2
    have h1 := block_mass x hx A (bstart 0 E e) e
    have h2 := (hblk e he).1
    have h3 := hrow _ hs
    simp only [hc] at h2
    linarith
  · rw [range_eq_Ico]
    have : (E.card : ℝ) * (1 / b) ≤ ∑ t ∈ Ico 0 n, c t := hcard
    rw [mul_one_div, div_le_iff₀ hb0] at this
    linarith

end Mwds
