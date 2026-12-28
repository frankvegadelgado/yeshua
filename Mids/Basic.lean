module

public import Mathlib

@[expose] public section

/-!
# Independent dominating sets

A graph is a relation `R` on a type `α`. A set `D` *dominates* `R` when every vertex is in `D` or is
related to a vertex of `D`; it is *independent* when no two of its vertices are related, and an
*independent dominating set* (IDS) when it is both.

* `card_le_of_dom`: if every vertex has at most `Δ` neighbors, a dominating set `S` satisfies
  `n ≤ (Δ + 1) |S|`.
* `ind_card_le`: an independent set has at most `Δ |S|` vertices for every dominating set `S`, so
  every maximal independent set approximates the minimum IDS within `Δ`.
* `exists_ids_extending`: every independent set is contained in an IDS.
-/

open Finset
open scoped Classical

namespace Mids

section Basic

variable {α : Type*}

/-- `D` dominates the graph `R`: every vertex is in `D` or is related to a vertex of `D`. -/
def IsDom (R : α → α → Prop) (D : Finset α) : Prop := ∀ x, x ∈ D ∨ ∃ y ∈ D, R y x

/-- No two vertices of `S` are related. -/
def IsInd (R : α → α → Prop) (S : Finset α) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ R x y

/-- `S` is an independent dominating set of `R`. -/
def IsIDS (R : α → α → Prop) (S : Finset α) : Prop := IsInd R S ∧ IsDom R S

/-- If every vertex has at most `Δ` neighbors, a dominating set `S` satisfies `n ≤ (Δ + 1) |S|`. -/
theorem card_le_of_dom [Fintype α] {R : α → α → Prop} {Δ : ℕ}
    (hΔ : ∀ y, (univ.filter (R y)).card ≤ Δ) {S : Finset α} (hS : IsDom R S) :
    Fintype.card α ≤ (Δ + 1) * S.card := by
  have hsub : (univ : Finset α) ⊆ S.biUnion fun y => insert y (univ.filter (R y)) := by
    intro x _
    rcases hS x with h | ⟨y, hy, hr⟩
    · exact mem_biUnion.mpr ⟨x, h, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨y, hy, mem_insert_of_mem (by simpa using hr)⟩
  calc Fintype.card α = (univ : Finset α).card := card_univ.symm
    _ ≤ (S.biUnion fun y => insert y (univ.filter (R y))).card := card_le_card hsub
    _ ≤ ∑ y ∈ S, (insert y (univ.filter (R y))).card := card_biUnion_le
    _ ≤ ∑ _y ∈ S, (Δ + 1) := sum_le_sum fun y _ =>
        (card_insert_le _ _).trans (Nat.add_le_add_right (hΔ y) 1)
    _ = (Δ + 1) * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- An independent set has at most `Δ |S|` vertices for every dominating set `S`, when every
vertex has at most `Δ` neighbors and `1 ≤ Δ`. -/
theorem ind_card_le [Fintype α] {R : α → α → Prop} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, (univ.filter fun u => R v u).card ≤ Δ) {M S : Finset α}
    (hM : IsInd R M) (hS : IsDom R S) : M.card ≤ Δ * S.card := by
  have hsub : M ⊆ S.biUnion fun s => M.filter fun m => m = s ∨ R s m := by
    intro m hm
    rcases hS m with h | ⟨y, hy, hyR⟩
    · exact mem_biUnion.mpr ⟨m, h, mem_filter.mpr ⟨hm, Or.inl rfl⟩⟩
    · exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hm, Or.inr hyR⟩⟩
  have hone : ∀ s ∈ S, (M.filter fun m => m = s ∨ R s m).card ≤ Δ := by
    intro s _
    by_cases hs : s ∈ M
    · have : (M.filter fun m => m = s ∨ R s m) ⊆ {s} := by
        intro m hm
        obtain ⟨hmM, h | h⟩ := mem_filter.mp hm
        · simp [h]
        · exact absurd h (hM s hs m hmM)
      exact (card_le_card this).trans (by simpa using hΔ)
    · have : (M.filter fun m => m = s ∨ R s m) ⊆ univ.filter fun u => R s u := by
        intro m hm
        obtain ⟨hmM, h | h⟩ := mem_filter.mp hm
        · exact absurd (h ▸ hmM) hs
        · exact mem_filter.mpr ⟨mem_univ _, h⟩
      exact (card_le_card this).trans (hdeg s)
  calc M.card ≤ (S.biUnion fun s => M.filter fun m => m = s ∨ R s m).card := card_le_card hsub
    _ ≤ ∑ s ∈ S, (M.filter fun m => m = s ∨ R s m).card := card_biUnion_le
    _ ≤ ∑ _s ∈ S, Δ := sum_le_sum hone
    _ = Δ * S.card := by simp [mul_comm]

/-- Every independent dominating set of a graph of maximum degree `Δ` has at most `Δ` times the
vertices of any dominating set. -/
theorem ids_card_le [Fintype α] {R : α → α → Prop} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, (univ.filter fun u => R v u).card ≤ Δ) {M S : Finset α}
    (hM : IsIDS R M) (hS : IsDom R S) : M.card ≤ Δ * S.card :=
  ind_card_le hΔ hdeg hM.1 hS

/-- Every independent set of a symmetric loopless graph is contained in an independent dominating
set. -/
theorem exists_ids_extending [Fintype α] {R : α → α → Prop} (hsymm : ∀ x y, R x y → R y x)
    (hirr : ∀ x, ¬ R x x) {I : Finset α} (hI : IsInd R I) : ∃ M, I ⊆ M ∧ IsIDS R M := by
  let F : Finset (Finset α) := univ.filter fun M => I ⊆ M ∧ IsInd R M
  have hne : F.Nonempty := ⟨I, mem_filter.mpr ⟨mem_univ _, subset_rfl, hI⟩⟩
  obtain ⟨M, hMF, hmax⟩ := exists_max_image F Finset.card hne
  obtain ⟨_, hIM, hMind⟩ := mem_filter.mp hMF
  refine ⟨M, hIM, hMind, fun x => ?_⟩
  by_contra hx
  push Not at hx
  obtain ⟨hxM, hxd⟩ := hx
  have hins : IsInd R (insert x M) := by
    intro a ha b hb
    rcases mem_insert.mp ha with h1 | h1
    · rcases mem_insert.mp hb with h2 | h2
      · rw [h1, h2]; exact hirr _
      · rw [h1]; exact fun h => hxd b h2 (hsymm _ _ h)
    · rcases mem_insert.mp hb with h2 | h2
      · rw [h2]; exact hxd a h1
      · exact hMind a h1 b h2
  have hmem : insert x M ∈ F :=
    mem_filter.mpr ⟨mem_univ _, hIM.trans (subset_insert _ _), hins⟩
  have := hmax _ hmem
  rw [card_insert_of_notMem hxM] at this
  omega

end Basic


end Mids
