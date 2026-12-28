module

public import Mwds.Bonferroni
public import Mwds.Domination

@[expose] public section

/-!
# Dominating sets and hitting sets

Let `R` be a symmetric graph on a finite type, `Y` a set of vertices and `X` a set of vertices
disjoint from `Y` that contains all neighbors of the vertices of `Y`. A dominating set `D` gives a set
`T ⊆ X` that meets the neighborhood of every `y ∈ Y` and has at most `|D ∩ (X ∪ Y)|` vertices
(`dom_hits`). If no set of at most `K` points of `X` meets all these neighborhoods, then
`|D ∩ (X ∪ Y)| ≥ K + 1` (`dom_card_lower`). If moreover `s` pairwise disjoint closed neighborhoods
lie outside `X ∪ Y`, then `|D| ≥ K + 1 + s` (`dom_lower`). This is Lemma `count` of the paper, and
with `exists_uncovered_le` it gives Lemma `bonf`.
-/

open Finset
open scoped Classical

namespace Mwds

section Hitting

variable {α : Type*} [Fintype α] {R : α → α → Prop}

/-- The neighbors of `y` in `X`. -/
noncomputable def nbr (R : α → α → Prop) (X : Finset α) (y : α) : Finset α := X.filter (R y)

/-- The closed neighborhood of `v`. -/
noncomputable def cnbr (R : α → α → Prop) (v : α) : Finset α := insert v (univ.filter (R v))

theorem dom_hits (hsym : ∀ x y, R x y → R y x) {D : Finset α} (hD : IsDom R D) {X Y : Finset α}
    (hXY : Disjoint X Y) (hY : ∀ y ∈ Y, (∃ x, R y x) ∧ ∀ x, R y x → x ∈ X) :
    ∃ T ⊆ X, T.card ≤ (D ∩ (X ∪ Y)).card ∧ ∀ y ∈ Y, ¬ Disjoint T (nbr R X y) := by
  let f : α → α := fun y => if h : ∃ x, R y x then h.choose else y
  have hf : ∀ y ∈ Y, R y (f y) := by
    intro y hy
    have h := (hY y hy).1
    simp only [f, dif_pos h]
    exact h.choose_spec
  refine ⟨(D ∩ X) ∪ (D ∩ Y).image f, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with h | h
    · exact (mem_inter.mp h).2
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      have hyY := (mem_inter.mp hy).2
      exact (hY y hyY).2 _ (hf y hyY)
  · have hunion : D ∩ (X ∪ Y) = (D ∩ X) ∪ (D ∩ Y) := inter_union_distrib_left D X Y
    have hdisj : Disjoint (D ∩ X) (D ∩ Y) :=
      Disjoint.mono inter_subset_right inter_subset_right hXY
    calc ((D ∩ X) ∪ (D ∩ Y).image f).card ≤ (D ∩ X).card + ((D ∩ Y).image f).card :=
          card_union_le _ _
      _ ≤ (D ∩ X).card + (D ∩ Y).card := Nat.add_le_add_left card_image_le _
      _ = (D ∩ (X ∪ Y)).card := by rw [hunion, card_union_of_disjoint hdisj]
  · intro y hy
    rcases hD y with h | ⟨z, hzD, hzy⟩
    · refine not_disjoint_iff.mpr ⟨f y, ?_, ?_⟩
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨y, mem_inter.mpr ⟨h, hy⟩, rfl⟩))
      · exact mem_filter.mpr ⟨(hY y hy).2 _ (hf y hy), hf y hy⟩
    · have hyz : R y z := hsym _ _ hzy
      have hzX : z ∈ X := (hY y hy).2 z hyz
      refine not_disjoint_iff.mpr ⟨z, ?_, mem_filter.mpr ⟨hzX, hyz⟩⟩
      exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hzD, hzX⟩))

theorem dom_card_lower (hsym : ∀ x y, R x y → R y x) {D : Finset α} (hD : IsDom R D) {X Y : Finset α}
    (hXY : Disjoint X Y) (hY : ∀ y ∈ Y, (∃ x, R y x) ∧ ∀ x, R y x → x ∈ X) {K : ℕ}
    (hmiss : ∀ Z ⊆ X, Z.card ≤ K → ∃ y ∈ Y, Disjoint Z (nbr R X y)) :
    K + 1 ≤ (D ∩ (X ∪ Y)).card := by
  obtain ⟨T, hTX, hTc, hT⟩ := dom_hits hsym hD hXY hY
  by_contra hlt
  obtain ⟨y, hy, hd⟩ := hmiss T hTX (by omega)
  exact hT y hy hd

/-- If `L ≤ |D ∩ (X ∪ Y)|` and `s` pairwise disjoint closed neighborhoods lie outside `X ∪ Y`,
then `|D| ≥ L + s`. -/
theorem dom_pack (hsym : ∀ x y, R x y → R y x) {D : Finset α} (hD : IsDom R D) {X Y : Finset α}
    {L : ℕ} (h1 : L ≤ (D ∩ (X ∪ Y)).card)
    {ι : Type*} (s : Finset ι) (v : ι → α)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => cnbr R (v i))
    (hout : ∀ i ∈ s, ∀ z ∈ cnbr R (v i), z ∉ X ∪ Y) :
    L + s.card ≤ D.card := by
  have hex : ∀ i ∈ s, ∃ z ∈ D, z ∈ cnbr R (v i) := by
    intro i _
    rcases hD (v i) with h | ⟨z, hzD, hz⟩
    · exact ⟨v i, h, mem_insert_self _ _⟩
    · exact ⟨z, hzD, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hsym _ _ hz⟩)⟩
  let g : ι → α := fun i => if h : i ∈ s then (hex i h).choose else v i
  have hg : ∀ i ∈ s, g i ∈ D ∧ g i ∈ cnbr R (v i) := by
    intro i hi
    simp only [g, dif_pos hi]
    exact (hex i hi).choose_spec
  have hgD : ∀ i ∈ s, g i ∈ D := fun i hi => (hg i hi).1
  have hgn : ∀ i ∈ s, g i ∈ cnbr R (v i) := fun i hi => (hg i hi).2
  have hinj : Set.InjOn g (s : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have := hdisj hi hj hne
    exact (Finset.disjoint_left.mp this) (hgn i hi) (hij ▸ hgn j hj)
  have hsub : s.image g ⊆ D \ (X ∪ Y) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact mem_sdiff.mpr ⟨hgD i hi, hout i hi _ (hgn i hi)⟩
  have h2 : s.card ≤ (D \ (X ∪ Y)).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have h3 := card_sdiff_add_card_inter D (X ∪ Y)
  omega


theorem dom_lower (hsym : ∀ x y, R x y → R y x) {D : Finset α} (hD : IsDom R D) {X Y : Finset α}
    (hXY : Disjoint X Y) (hY : ∀ y ∈ Y, (∃ x, R y x) ∧ ∀ x, R y x → x ∈ X) {K : ℕ}
    (hmiss : ∀ Z ⊆ X, Z.card ≤ K → ∃ y ∈ Y, Disjoint Z (nbr R X y))
    {ι : Type*} (s : Finset ι) (v : ι → α)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => cnbr R (v i))
    (hout : ∀ i ∈ s, ∀ z ∈ cnbr R (v i), z ∉ X ∪ Y) :
    K + 1 + s.card ≤ D.card :=
  dom_pack hsym hD (dom_card_lower hsym hD hXY hY hmiss) s v hdisj hout

end Hitting

end Mwds
