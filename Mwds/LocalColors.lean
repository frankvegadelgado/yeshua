module

public import Mathlib

@[expose] public section

/-!
# Local color bound (Proposition `localcolors`)

Let `x` be a fractional cover of the groups by the candidates with `x(I(Q)) ≥ α` for each group
`Q`, and let `visible a` be the set of groups `Q` with `a ∈ I(Q)`. If the prices `p_Q ≥ 0` satisfy
`∑_{Q ∈ visible a} p_Q ≤ g (|visible a|)` for every candidate `a`, and the selected set has at
most `∑ p_Q` vertices, then `|T| ≤ (1/α) ∑ x_a g(q_a) ≤ g(q) τ / α` (`local_color_bound`). The
prices are those of Lemma `round`, which is not formalized.
-/

open Finset

namespace Mwds

variable {Cand Grp : Type*} [Fintype Cand] [Fintype Grp] [DecidableEq Grp]

theorem local_color_bound (visible : Cand → Finset Grp) (x : Cand → ℝ) (hx : ∀ a, 0 ≤ x a)
    {α : ℝ} (hα : 0 < α) (hadm : ∀ Q : Grp, α ≤ ∑ a with Q ∈ visible a, x a)
    (p : Grp → ℝ) (hp : ∀ Q, 0 ≤ p Q) (g : ℕ → ℝ)
    (hg : ∀ a, ∑ Q ∈ visible a, p Q ≤ g (visible a).card) {T : ℝ} (hT : T ≤ ∑ Q, p Q) :
    T ≤ (1 / α) * ∑ a, x a * g (visible a).card := by
  have h1 : ∑ Q, p Q ≤ ∑ Q, p Q * ((1 / α) * ∑ a with Q ∈ visible a, x a) := by
    refine sum_le_sum fun Q _ => ?_
    have : 1 ≤ (1 / α) * ∑ a with Q ∈ visible a, x a := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hα, one_mul]
      exact hadm Q
    nlinarith [hp Q]
  have hQ : ∀ Q, p Q * ((1 / α) * ∑ a with Q ∈ visible a, x a) =
      (1 / α) * ∑ a, if Q ∈ visible a then x a * p Q else 0 := by
    intro Q
    have : ∑ a, (if Q ∈ visible a then x a * p Q else 0) =
        (∑ a, if Q ∈ visible a then x a else 0) * p Q := by
      rw [sum_mul]; exact sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [this, sum_filter]; ring
  have h2 : ∑ Q, p Q * ((1 / α) * ∑ a with Q ∈ visible a, x a) =
      (1 / α) * ∑ a, x a * ∑ Q ∈ visible a, p Q := by
    simp_rw [hQ]
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun Q _ => rfl
    ext Q; simp
  have h3 : (1 / α) * ∑ a, x a * ∑ Q ∈ visible a, p Q ≤ (1 / α) * ∑ a, x a * g (visible a).card :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg a) (hx a))
      (by positivity)
  linarith

/-- With `g` nondecreasing, `q_a ≤ q` and `∑ x_a = τ`: `|T| ≤ g(q) τ / α`. -/
theorem local_color_max (visible : Cand → Finset Grp) (x : Cand → ℝ) (hx : ∀ a, 0 ≤ x a)
    {α : ℝ} (hα : 0 < α) (hadm : ∀ Q : Grp, α ≤ ∑ a with Q ∈ visible a, x a)
    (p : Grp → ℝ) (hp : ∀ Q, 0 ≤ p Q) (g : ℕ → ℝ) (hgm : Monotone g)
    (hg : ∀ a, ∑ Q ∈ visible a, p Q ≤ g (visible a).card) {T : ℝ} (hT : T ≤ ∑ Q, p Q)
    (q : ℕ) (hq : ∀ a, (visible a).card ≤ q) {τ : ℝ} (hτ : ∑ a, x a ≤ τ) (hg0 : 0 ≤ g q) :
    T ≤ g q * τ / α := by
  have h := local_color_bound visible x hx hα hadm p hp g hg hT
  have h2 : ∑ a, x a * g (visible a).card ≤ ∑ a, x a * g q :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hgm (hq a)) (hx a)
  rw [← sum_mul] at h2
  have h3 : (∑ a, x a) * g q ≤ τ * g q := mul_le_mul_of_nonneg_right hτ hg0
  calc T ≤ (1 / α) * ∑ a, x a * g (visible a).card := h
    _ ≤ (1 / α) * (τ * g q) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = g q * τ / α := by ring

end Mwds
