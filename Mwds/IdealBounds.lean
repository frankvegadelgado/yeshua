module

public import Mathlib

@[expose] public section

/-!
# Estimates for the complete system of `q²`-subsets of `q³` points

For `m` points and demands of `r` points, the fraction of demands that miss a fixed set of `K`
points is at least `(1 - r / (m - K)) ^ K` (`miss_ratio`). For `m = q³`, `r = q²`, `4 ≤ q`,
`K ≤ q s / 8` this is at least `exp (-s / 4)` (`miss_ge_exp`). The fraction containing a fixed set
of `j` points is at most `(r / m) ^ j` (`frac_le`), and the omitted term of the Bonferroni sum is at
most `(e / 8) ^ (s + 1)` (`tail_bound`), which is at most `0.15 exp (-s / 4)` (`tail_le_exp`).
-/

open Finset

namespace Mwds

section Bounds

theorem miss_ratio (m r K : ℕ) (hr : 0 < r) (h : r + K ≤ m) :
    (1 - (r : ℝ) / ((m : ℝ) - K)) ^ K ≤ ((m - K).choose r : ℝ) / (m.choose r : ℝ) := by
  have hc : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have hrK : (r + K : ℝ) ≤ m := by exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hmK : (0 : ℝ) < (m : ℝ) - K := by linarith
  have hx : 0 ≤ 1 - (r : ℝ) / ((m : ℝ) - K) := by
    rw [sub_nonneg, div_le_one hmK]; linarith
  have key : ∀ i ≤ K, (1 - (r : ℝ) / ((m : ℝ) - K)) ^ i ≤ ((m - i).choose r : ℝ) / (m.choose r : ℝ) := by
    intro i
    induction i with
    | zero => intro _; simp [div_self hc.ne']
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      obtain ⟨n, hn⟩ : ∃ n, m - i = n + 1 := ⟨m - i - 1, by omega⟩
      have hn' : m - (i + 1) = n := by omega
      have hnr : (n + 1 : ℝ) = (m : ℝ) - i := by
        have := congrArg (Nat.cast : ℕ → ℝ) hn
        push_cast [Nat.cast_sub (by omega : i ≤ m)] at this
        linarith
      have hid := Nat.choose_mul_succ_eq n r
      have hrn : r ≤ n + 1 := by omega
      have hidR : ((n.choose r : ℕ) : ℝ) * (n + 1) = ((n + 1).choose r : ℕ) * ((n : ℝ) + 1 - r) := by
        have := congrArg (Nat.cast : ℕ → ℝ) hid
        push_cast [Nat.cast_sub hrn] at this
        linarith
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hrec : ((n.choose r : ℕ) : ℝ) = ((n + 1).choose r : ℕ) * (1 - (r : ℝ) / ((n : ℝ) + 1)) := by
        field_simp
        linarith
      rw [hn', hrec]
      rw [hn] at ih'
      have hi1 : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
      have hle : (1 - (r : ℝ) / ((m : ℝ) - K)) ≤ 1 - (r : ℝ) / ((n : ℝ) + 1) := by
        rw [hnr]
        have : (r : ℝ) / ((m : ℝ) - i) ≤ (r : ℝ) / ((m : ℝ) - K) := by
          apply div_le_div_of_nonneg_left (by positivity) hmK
          linarith
        linarith
      rw [mul_div_right_comm, pow_succ]
      exact mul_le_mul ih' hle hx (by positivity)
  exact key K le_rfl

theorem exp_neg_le (q : ℕ) (hq : 3 ≤ q) :
    Real.exp (-(1 / ((q : ℝ) - 2))) ≤ 1 - 1 / ((q : ℝ) - 1) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hadd := Real.add_one_le_exp (1 / ((q : ℝ) - 2))
  have hpos := Real.exp_pos (1 / ((q : ℝ) - 2))
  rw [Real.exp_neg]
  have heq : 1 - 1 / ((q : ℝ) - 1) = ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
    field_simp; ring
  rw [heq, inv_le_comm₀ hpos (by positivity)]
  have : (((q : ℝ) - 2) / ((q : ℝ) - 1))⁻¹ = 1 / ((q : ℝ) - 2) + 1 := by
    field_simp; ring
  rw [this]
  exact hadd

theorem miss_ge_exp (q s K : ℕ) (hq : 4 ≤ q) (hKq : K ≤ q ^ 2) (hKs : (K : ℝ) ≤ q * s / 8) :
    Real.exp (-(s : ℝ) / 4) ≤ (((q ^ 3 - K).choose (q ^ 2) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ) := by
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < q ^ 2 := by positivity
  have hle : q ^ 2 + K ≤ q ^ 3 := by
    have : q ^ 3 = q * q ^ 2 := by ring
    nlinarith
  refine le_trans ?_ (miss_ratio (q ^ 3) (q ^ 2) K hq1 hle)
  have hKR : (K : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hKq
  have hmK : (0 : ℝ) < ((q ^ 3 : ℕ) : ℝ) - K := by
    have : ((q ^ 2 + K : ℕ) : ℝ) ≤ ((q ^ 3 : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at this ⊢
    nlinarith
  have hx : 1 - 1 / ((q : ℝ) - 1) ≤ 1 - ((q ^ 2 : ℕ) : ℝ) / (((q ^ 3 : ℕ) : ℝ) - K) := by
    have : ((q ^ 2 : ℕ) : ℝ) / (((q ^ 3 : ℕ) : ℝ) - K) ≤ 1 / ((q : ℝ) - 1) := by
      rw [div_le_div_iff₀ hmK (by linarith)]
      push_cast
      nlinarith
    linarith
  have h1 : Real.exp (-(1 / ((q : ℝ) - 2))) ≤ 1 - ((q ^ 2 : ℕ) : ℝ) / (((q ^ 3 : ℕ) : ℝ) - K) :=
    (exp_neg_le q (by omega)).trans hx
  have h0 : 0 ≤ Real.exp (-(1 / ((q : ℝ) - 2))) := (Real.exp_pos _).le
  calc Real.exp (-(s : ℝ) / 4) ≤ Real.exp (-((K : ℝ) / ((q : ℝ) - 2))) := by
        apply Real.exp_le_exp.mpr
        have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
        have : (K : ℝ) / ((q : ℝ) - 2) ≤ (s : ℝ) / 4 := by
          rw [div_le_div_iff₀ hq2 (by norm_num)]
          nlinarith [Nat.cast_nonneg (α := ℝ) s]
        linarith
    _ = (Real.exp (-(1 / ((q : ℝ) - 2)))) ^ K := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ h0 h1 K

/-- The fraction of `r`-subsets of `m` points containing `j` fixed points is at most `(r / m)^j`. -/
theorem frac_le (m r : ℕ) (hr : r ≤ m) (hm : 0 < m) :
    ∀ j ≤ r, (((m - j).choose (r - j) : ℕ) : ℝ) / (m.choose r : ℝ) ≤ ((r : ℝ) / m) ^ j := by
  have hc : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos hr
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro j
  induction j with
  | zero => intro _; simp [div_self hc.ne']
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    obtain ⟨n, hn⟩ : ∃ n, m - j = n + 1 := ⟨m - j - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, r - j = k + 1 := ⟨r - j - 1, by omega⟩
    have h1 : m - (j + 1) = n := by omega
    have h2 : r - (j + 1) = k := by omega
    have hid := Nat.add_one_mul_choose_eq n k
    have hnR : (n + 1 : ℝ) = (m : ℝ) - j := by
      have := congrArg (Nat.cast : ℕ → ℝ) hn
      push_cast [Nat.cast_sub (by omega : j ≤ m)] at this
      linarith
    have hkR : (k + 1 : ℝ) = (r : ℝ) - j := by
      have := congrArg (Nat.cast : ℕ → ℝ) hk
      push_cast [Nat.cast_sub (by omega : j ≤ r)] at this
      linarith
    have hidR : ((n : ℝ) + 1) * (n.choose k : ℕ) = ((n + 1).choose (k + 1) : ℕ) * ((k : ℝ) + 1) := by
      exact_mod_cast hid
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
    have hjr : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hn, hk] at ih'
    rw [h1, h2]
    have hrec : ((n.choose k : ℕ) : ℝ) =
        ((n + 1).choose (k + 1) : ℕ) * (((r : ℝ) - j) / ((m : ℝ) - j)) := by
      rw [← hnR, ← hkR]
      field_simp
      linarith
    rw [hrec, mul_div_right_comm, pow_succ]
    have hrm : ((r : ℝ) - j) / ((m : ℝ) - j) ≤ (r : ℝ) / m := by
      rw [div_le_div_iff₀ (by linarith) hmR]
      have : (r : ℝ) ≤ m := by exact_mod_cast hr
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_le_mul ih' hrm (by
      apply div_nonneg <;> linarith) (by positivity)

/-- The omitted term of the Bonferroni sum is at most `(e/8)^(s+1)`. -/
theorem tail_bound (q s K : ℕ) (hq : 4 ≤ q) (hsr : s + 1 ≤ q ^ 2) (hKs : (K : ℝ) ≤ q * s / 8) :
    (K.choose (s + 1) : ℝ) * ((((q ^ 3 - (s + 1)).choose (q ^ 2 - (s + 1)) : ℕ) : ℝ) /
      ((q ^ 3).choose (q ^ 2) : ℝ)) ≤ (Real.exp 1 / 8) ^ (s + 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hfrac := frac_le (q ^ 3) (q ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    (by positivity) (s + 1) hsr
  have hratio : (((q ^ 2 : ℕ) : ℝ) / ((q ^ 3 : ℕ) : ℝ)) = 1 / (q : ℝ) := by
    push_cast; field_simp
  rw [hratio] at hfrac
  have hj : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have hfac := Real.pow_div_factorial_le_exp (((s + 1 : ℕ) : ℝ)) hj.le (s + 1)
  have hchoose := Nat.choose_le_pow_div (α := ℝ) (s + 1) K
  have hfpos : (0 : ℝ) < (s + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hexp : Real.exp (((s + 1 : ℕ) : ℝ)) = (Real.exp 1) ^ (s + 1) := by
    rw [← Real.exp_nat_mul]; simp
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  -- C(K, j) ≤ K^j e^j / j^j
  have h1 : (K.choose (s + 1) : ℝ) ≤ ((K : ℝ) * Real.exp 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) := by
    refine hchoose.trans ?_
    have hj' : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) ^ (s + 1) := by positivity
    have hf2 : ((s + 1 : ℕ) : ℝ) ^ (s + 1) ≤ (Real.exp 1) ^ (s + 1) * (s + 1).factorial := by
      have := hfac
      rw [div_le_iff₀ hfpos, hexp] at this
      exact this
    have hf3 : 1 / ((s + 1).factorial : ℝ) ≤ (Real.exp 1) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) ^ (s + 1) := by
      rw [div_le_div_iff₀ hfpos hj']
      linarith
    calc (K : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) = (K : ℝ) ^ (s + 1) * (1 / ((s + 1).factorial : ℝ)) := by
          ring
      _ ≤ (K : ℝ) ^ (s + 1) * ((Real.exp 1) ^ (s + 1) / ((s + 1 : ℕ) : ℝ) ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hf3 (pow_nonneg hK0 _)
      _ = ((K : ℝ) * Real.exp 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) := by
          rw [div_pow, mul_pow]; ring
  calc (K.choose (s + 1) : ℝ) * _ ≤ ((K : ℝ) * Real.exp 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) *
        ((1 / (q : ℝ)) ^ (s + 1)) :=
        mul_le_mul h1 hfrac (by positivity) (by positivity)
    _ = ((K : ℝ) / q * Real.exp 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ (Real.exp 1 / 8) ^ (s + 1) := by
        apply pow_le_pow_left₀ (by positivity)
        have hKq : (K : ℝ) / q ≤ (s : ℝ) / 8 := by
          rw [div_le_iff₀ hq0]; nlinarith
        have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        rw [div_le_div_iff₀ hj (by norm_num)]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem exp_quarter_lt : Real.exp (1 / 4) < 1.2841 := by
  by_contra h
  push Not at h
  have h4 : (1.2841 : ℝ) ^ 4 ≤ (Real.exp (1 / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
  have : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this] at h4
  have := Real.exp_one_lt_d9
  norm_num at h4
  linarith

/-- `(e/8)^(s+1) ≤ 0.15 exp (-s/4)` for `s ≥ 1`. -/
theorem tail_le_exp (s : ℕ) (hs : 1 ≤ s) :
    (Real.exp 1 / 8) ^ (s + 1) ≤ 0.15 * Real.exp (-(s : ℝ) / 4) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have he1 := Real.exp_one_lt_d9
  have he0 := Real.exp_one_gt_d9
  have hq := exp_quarter_lt
  have hq0 := Real.exp_pos (1 / 4)
  have hsplit : Real.exp (((t + 1 : ℕ) : ℝ) / 4) = Real.exp (1 / 4) * (Real.exp (1 / 4)) ^ t := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hneg : Real.exp (-((t + 1 : ℕ) : ℝ) / 4) = (Real.exp (((t + 1 : ℕ) : ℝ) / 4))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, hsplit]
  have hbase : Real.exp 1 / 8 * Real.exp (1 / 4) ≤ 1 := by
    have : Real.exp 1 / 8 * Real.exp (1 / 4) < 2.7182818286 / 8 * 1.2841 := by
      apply mul_lt_mul'' (by linarith) hq (by positivity) hq0.le
    linarith [this]
  have hpowle : (Real.exp 1 / 8 * Real.exp (1 / 4)) ^ t ≤ 1 :=
    pow_le_one₀ (by positivity) hbase
  have hfirst : (Real.exp 1 / 8) ^ 2 * Real.exp (1 / 4) ≤ 0.15 := by
    have h1 : (Real.exp 1 / 8) ^ 2 < (2.7182818286 / 8) ^ 2 := by
      apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have h2 : (Real.exp 1 / 8) ^ 2 * Real.exp (1 / 4) < (2.7182818286 / 8) ^ 2 * 1.2841 :=
      mul_lt_mul'' h1 hq (by positivity) hq0.le
    norm_num at h2 ⊢
    linarith
  have hE : (0 : ℝ) < Real.exp (1 / 4) * (Real.exp (1 / 4)) ^ t := by positivity
  rw [le_mul_inv_iff₀ hE]
  have hprod : (Real.exp 1 / 8) ^ (t + 1 + 1) * (Real.exp (1 / 4) * (Real.exp (1 / 4)) ^ t) =
      ((Real.exp 1 / 8) ^ 2 * Real.exp (1 / 4)) * (Real.exp 1 / 8 * Real.exp (1 / 4)) ^ t := by
    rw [mul_pow]; ring
  rw [hprod]
  calc ((Real.exp 1 / 8) ^ 2 * Real.exp (1 / 4)) * (Real.exp 1 / 8 * Real.exp (1 / 4)) ^ t
      ≤ 0.15 * 1 := mul_le_mul hfirst hpowle (by positivity) (by norm_num)
    _ = 0.15 := mul_one _

end Bounds

end Mwds
