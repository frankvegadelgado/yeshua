module

public import Mids.Main

@[expose] public section

/-!
# A Conditional Route to P = NP via Independent Domination

Let `PEqNP` be the statement `P = NP`. Let `IDSApprox Δ r` be the statement that a polynomial-time
algorithm returns, for every bipartite graph of maximum degree at most `Δ`, an independent
dominating set with at most `r` times the vertices of a minimum one.

The hypotheses of `pnp` are named:

* `IDSHardness`: the hardness theorem of Chlebík and Chlebíková (Information and Computation 206,
  2008, Theorem 5) with the constant `δ` in the range `2/5 < δ < 1`, an additional hypothesis.
* `ReductionRatio`: the algorithm of the reduction (a proper edge coloring, a maximal independent
  set of the occurrence graph, which is a `4`-approximation there, and its decoding by `decode`) has, for some `Δ ≥ Δ₀`, a factor `r < δ Δ`.
-/

namespace Mids

/-- Hardness: for `Δ ≥ Δ₀`, a polynomial-time algorithm for the minimum independent dominating set
on bipartite graphs of maximum degree at most `Δ` with a factor `r < δ Δ` (`IDSApprox Δ r`) gives
`P = NP` (`PEqNP`). -/
def IDSHardness (PEqNP : Prop) (IDSApprox : ℕ → ℝ → Prop) (δ : ℝ) (Δ₀ : ℕ) : Prop :=
  ∀ Δ : ℕ, Δ₀ ≤ Δ → ∀ r : ℝ, r < δ * Δ → IDSApprox Δ r → PEqNP

/-- The algorithm of the reduction has, for some `Δ ≥ Δ₀`, a factor `r < δ Δ`. -/
def ReductionRatio (IDSApprox : ℕ → ℝ → Prop) (δ : ℝ) (Δ₀ : ℕ) : Prop :=
  ∃ Δ : ℕ, Δ₀ ≤ Δ ∧ ∃ r : ℝ, r < δ * Δ ∧ IDSApprox Δ r

/-- Theorem `thm:pnp`: with `2/5 < δ < 1` and `3 ≤ Δ₀`, the hardness `IDSHardness` and the factor
`ReductionRatio` of the algorithm give `P = NP`. -/
theorem pnp :
    ∀ (PEqNP : Prop) (IDSApprox : ℕ → ℝ → Prop) (δ : ℝ) (Δ₀ : ℕ), 2 / 5 < δ → δ < 1 → 3 ≤ Δ₀ →
      IDSHardness PEqNP IDSApprox δ Δ₀ → ReductionRatio IDSApprox δ Δ₀ → PEqNP := by
  intro PEqNP IDSApprox δ Δ₀ _ _ _ hH hR
  obtain ⟨Δ, hΔ, r, hr, hA⟩ := hR
  exact hH Δ hΔ r hr hA

end Mids
