module

public import Mathlib

@[expose] public section

/-!
# The ratio `512 ln q`

Let `d = N + 1`, `q = ⌈ln d⌉`, `m = q³`, and let `s` be the largest odd integer with
`(m + 1)^(4 s) ≤ N`. Put `K = ⌊q s / 8⌋`. For `q ≥ 500` we have `q² + 1 ≤ 512 ln q (K + 2)`
(`ratio_bound`). Only `q - 1 < ln (N + 1)` and `N < (m + 1)^(4 (s + 2))` are used.
-/

namespace Mwds

theorem ratio_key (q s N : ℕ) (hq : 500 ≤ q) (hX : (q : ℝ) - 1 < Real.log (N + 1))
    (hs : N < (q ^ 3 + 1) ^ (4 * (s + 2))) :
    (q : ℝ) * Real.log (N + 1) ≤ 256 * Real.log q * (((q * s / 8 : ℕ) : ℝ) + 2) := by
  have hq0 : (500 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hLpos : 0 < Real.log q := Real.log_pos (by linarith)
  set L := Real.log q with hL
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra h
    have hN0 : N = 0 := by
      by_contra hne
      exact h (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
    rw [hN0] at hX
    simp at hX
    linarith
  have hL64 : 64 * L + 3 ≤ q := by
    have h1 : Real.log ((q : ℝ) / 128) ≤ (q : ℝ) / 128 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hqpos.ne' (by norm_num)] at h1
    have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    have h2 := Real.log_two_lt_d9
    linarith
  have hlog4 : Real.log ((q : ℝ) ^ 3 + 1) ≤ 4 * L := by
    have h3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : (q : ℝ) ^ 4 = q * q ^ 3 := by ring
    have : ((q : ℝ) ^ 3 + 1) ≤ (q : ℝ) ^ 4 := by nlinarith
    refine (Real.log_le_log (by positivity) this).trans (le_of_eq ?_)
    rw [Real.log_pow, hL]; norm_num
  have hlogN : Real.log N < 16 * ((s : ℝ) + 2) * L := by
    have hc : (((q ^ 3 + 1) ^ (4 * (s + 2)) : ℕ) : ℝ) = ((q : ℝ) ^ 3 + 1) ^ (4 * (s + 2)) := by
      push_cast; rfl
    have h := Real.log_lt_log (by linarith : (0 : ℝ) < N)
      (by rw [← hc]; exact_mod_cast hs : (N : ℝ) < ((q : ℝ) ^ 3 + 1) ^ (4 * (s + 2)))
    rw [Real.log_pow] at h
    push_cast at h
    have hs0 : (0 : ℝ) ≤ 4 * ((s : ℝ) + 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog4 hs0]
  have hXa : Real.log ((N : ℝ) + 1) ≤ Real.log N + 1 := by
    have h2N : (N : ℝ) + 1 ≤ 2 * N := by linarith
    have := Real.log_le_log (by linarith) h2N
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have h2 := Real.log_two_lt_d9
    linarith
  set X := Real.log ((N : ℝ) + 1) with hXdef
  have h32 : X ≤ 32 * L * s := by nlinarith
  have hK' : q * s ≤ 8 * (q * s / 8) + 8 := by
    generalize q * s = n; omega
  have hKR : (q : ℝ) * s ≤ 8 * ((q * s / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast hK'
  have h8 : (q : ℝ) * X ≤ 32 * L * ((q : ℝ) * s) := by
    have := mul_le_mul_of_nonneg_left h32 hqpos.le
    nlinarith
  have h9 : (q : ℝ) * s ≤ 8 * (((q * s / 8 : ℕ) : ℝ) + 2) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 32 * L)]

/-- `|D| ≤ 512 ln q (K + 2)` for the dominating set of size `q² + 1`. -/
theorem ratio_bound (q s N : ℕ) (hq : 500 ≤ q) (hX : (q : ℝ) - 1 < Real.log (N + 1))
    (hs : N < (q ^ 3 + 1) ^ (4 * (s + 2))) :
    ((q ^ 2 + 1 : ℕ) : ℝ) ≤ 512 * Real.log q * (((q * s / 8 : ℕ) : ℝ) + 2) := by
  have hq0 : (500 : ℝ) ≤ q := by exact_mod_cast hq
  have hk := ratio_key q s N hq hX hs
  have h1 : (q : ℝ) * ((q : ℝ) - 1) ≤ q * Real.log (N + 1) :=
    mul_le_mul_of_nonneg_left hX.le (by linarith)
  push_cast
  nlinarith

/-- The arithmetic of the last step of Proposition `randomcert`: with `τ ≤ q + 1` and `R ≤ d + 1`,
`2 (q + 1) (1 + ln (d + 1)) ≤ 2048 ln q (K + 2)`. -/
theorem ratio_colors (q s N : ℕ) (hq : 500 ≤ q) (hX : (q : ℝ) - 1 < Real.log (N + 1))
    (hs : N < (q ^ 3 + 1) ^ (4 * (s + 2))) :
    2 * ((q : ℝ) + 1) * (1 + Real.log ((N : ℝ) + 2)) ≤
      2048 * Real.log q * (((q * s / 8 : ℕ) : ℝ) + 2) := by
  have hq0 : (500 : ℝ) ≤ q := by exact_mod_cast hq
  have hk := ratio_key q s N hq hX hs
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra h
    have hN0 : N = 0 := by
      by_contra hne
      exact h (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne)
    rw [hN0] at hX
    simp at hX
    linarith
  have hlog2 : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) + 1) + 1 := by
    have h2 : (N : ℝ) + 2 ≤ 2 * ((N : ℝ) + 1) := by linarith
    have := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have h3 := Real.log_two_lt_d9
    linarith
  set X := Real.log ((N : ℝ) + 1) with hXdef
  have hX2 : 2 ≤ X := by linarith
  have h1 : 2 * ((q : ℝ) + 1) * (1 + Real.log ((N : ℝ) + 2)) ≤ 8 * (q * X) := by
    have h1' : 1 + Real.log ((N : ℝ) + 2) ≤ 2 * X := by linarith
    have h2' : (q : ℝ) + 1 ≤ 2 * q := by linarith
    have hl0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    have := mul_le_mul h2' h1' (by linarith) (by positivity)
    nlinarith
  linarith

end Mwds
