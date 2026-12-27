module

public import Mathlib

@[expose] public section

/-!
# Dominating sets and the transfer of an approximation

A graph is a relation `R` on a type `α`; a set `D` *dominates* `R` when every vertex is in `D` or is
related to a vertex of `D`. For a weight function `w` the weight of `D` is `wt w D`.

Let `A` be a graph on `V` and `R` a graph on `W` with a weight function `w` on `W`. A *lift* with
loss `cL` sends every dominating set `S` of `A` to a dominating set of `R` of weight at most
`cL * |S|`. A *decoder* with loss `cP` sends every dominating set `D` of `R` to a dominating set of
`A` with at most `cP * w(D)` vertices. If `D` is a dominating set of `R` of weight at most `ρ` times
the weight of every dominating set of `R`, then the decoder gives a dominating set of `A` with at
most `cL * cP * ρ` times the number of vertices of every dominating set of `A` (`transfer`).
-/

open scoped Classical

namespace Mwds

section Domination

variable {α : Type*}

/-- `D` dominates the graph `R`: every vertex is in `D` or is related to a vertex of `D`. -/
def IsDom (R : α → α → Prop) (D : Finset α) : Prop := ∀ x, x ∈ D ∨ ∃ y ∈ D, R y x

/-- The weight of a finite set of vertices. -/
noncomputable def wt (w : α → ℝ) (D : Finset α) : ℝ := ∑ x ∈ D, w x

theorem wt_nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (D : Finset α) : 0 ≤ wt w D :=
  Finset.sum_nonneg fun x _ => hw x

/-- If every vertex dominates at most `Δ` other vertices, a dominating set `S` satisfies
`n ≤ (Δ + 1) |S|`. -/
theorem card_le_of_dom [Fintype α] {R : α → α → Prop} {Δ : ℕ}
    (hΔ : ∀ y, (Finset.univ.filter (R y)).card ≤ Δ) {S : Finset α} (hS : IsDom R S) :
    Fintype.card α ≤ (Δ + 1) * S.card := by
  have hsub : (Finset.univ : Finset α) ⊆ S.biUnion fun y => insert y (Finset.univ.filter (R y)) := by
    intro x _
    rcases hS x with h | ⟨y, hy, hr⟩
    · exact Finset.mem_biUnion.mpr ⟨x, h, Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_insert_of_mem (by simpa using hr)⟩
  calc Fintype.card α = (Finset.univ : Finset α).card := Finset.card_univ.symm
    _ ≤ (S.biUnion fun y => insert y (Finset.univ.filter (R y))).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ S, (insert y (Finset.univ.filter (R y))).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ S, (Δ + 1) := Finset.sum_le_sum fun y _ =>
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hΔ y) 1)
    _ = (Δ + 1) * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Domination

section Transfer

variable {V W : Type*} (A : V → V → Prop) (R : W → W → Prop) (w : W → ℝ)

/-- A lift with loss `cL`: every dominating set `S` of `A` gives a dominating set of `R` of weight
at most `cL * |S|`. -/
structure Lift (cL : ℝ) where
  toFun : Finset V → Finset W
  dom : ∀ S, IsDom A S → IsDom R (toFun S)
  cost : ∀ S, IsDom A S → wt w (toFun S) ≤ cL * S.card

/-- A decoder with loss `cP`: every dominating set `D` of `R` gives a dominating set of `A` with at
most `cP * w(D)` vertices. -/
structure Decoder (cP : ℝ) where
  toFun : Finset W → Finset V
  dom : ∀ D, IsDom R D → IsDom A (toFun D)
  card : ∀ D, IsDom R D → ((toFun D).card : ℝ) ≤ cP * wt w D

variable {A R w}

/-- Transfer: if `D` is a dominating set of `R` of weight at most `ρ` times the weight of every
dominating set of `R`, a lift with loss `cL` and a decoder with loss `cP` give a dominating set of
`A` with at most `cL * cP * ρ` times the number of vertices of every dominating set of `A`. -/
theorem transfer {cL cP ρ : ℝ} (L : Lift A R w cL) (P : Decoder A R w cP) (hP : 0 ≤ cP)
    (hρ : 0 ≤ ρ) {D : Finset W} (hD : IsDom R D)
    (happ : ∀ D', IsDom R D' → wt w D ≤ ρ * wt w D') :
    IsDom A (P.toFun D) ∧
      ∀ S, IsDom A S → ((P.toFun D).card : ℝ) ≤ cL * cP * ρ * S.card := by
  refine ⟨P.dom D hD, fun S hS => ?_⟩
  have h1 : ((P.toFun D).card : ℝ) ≤ cP * wt w D := P.card D hD
  have h2 : wt w D ≤ ρ * wt w (L.toFun S) := happ _ (L.dom S hS)
  have h3 : wt w (L.toFun S) ≤ cL * S.card := L.cost S hS
  calc ((P.toFun D).card : ℝ) ≤ cP * wt w D := h1
    _ ≤ cP * (ρ * wt w (L.toFun S)) := mul_le_mul_of_nonneg_left h2 hP
    _ ≤ cP * (ρ * (cL * S.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hρ) hP
    _ = cL * cP * ρ * S.card := by ring

end Transfer

end Mwds
