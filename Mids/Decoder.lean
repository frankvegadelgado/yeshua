module

public import Mids.Basic
public import Mids.Occurrence

@[expose] public section

/-!
# The decoder by occurrences

Let `S` be an independent dominating set of the occurrence graph `B(G)`. The *count* of a vertex
`v` of `G` is the number of its copies `(v, c)` in `S`. The decoder visits the vertices of `G` by
decreasing count and takes a vertex when none of its neighbors has been taken (`greedy`). The
result is always an independent dominating set of `G` (`greedy_ids`). When `S` contains all the
copies of an independent dominating set `D` of `G`, the decoder returns `D` (`decode_lift`).
-/

open Finset
open scoped Classical

namespace Mids

section Greedy

variable {α : Type*} (R : α → α → Prop)

/-- Take `v` unless a vertex already taken is related to it. -/
noncomputable def pick (T : Finset α) (v : α) : Finset α :=
  if ∃ t ∈ T, R t v then T else insert v T

/-- The vertices taken when the list `l` is visited in order. -/
noncomputable def greedy (l : List α) : Finset α := l.foldl (pick R) ∅

variable {R}

theorem subset_pick (T : Finset α) (v : α) : T ⊆ pick R T v := by
  unfold pick
  split_ifs
  · exact subset_rfl
  · exact subset_insert _ _

theorem subset_foldl (l : List α) : ∀ T : Finset α, T ⊆ l.foldl (pick R) T := by
  induction l with
  | nil => intro T; exact subset_rfl
  | cons a l ih => intro T; exact (subset_pick T a).trans (ih _)

theorem pick_ind (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) {T : Finset α}
    (hT : IsInd R T) (v : α) : IsInd R (pick R T v) := by
  unfold pick
  split_ifs with h
  · exact hT
  · push Not at h
    intro a ha b hb
    rcases mem_insert.mp ha with h1 | h1
    · rcases mem_insert.mp hb with h2 | h2
      · rw [h1, h2]; exact hirr _
      · rw [h1]; exact fun hr => h b h2 (hsymm _ _ hr)
    · rcases mem_insert.mp hb with h2 | h2
      · rw [h2]; exact h a h1
      · exact hT a h1 b h2

theorem foldl_ind (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) (l : List α) :
    ∀ T : Finset α, IsInd R T → IsInd R (l.foldl (pick R) T) := by
  induction l with
  | nil => intro T hT; exact hT
  | cons a l ih => intro T hT; exact ih _ (pick_ind hsymm hirr hT a)

theorem foldl_dom (l : List α) :
    ∀ T : Finset α, ∀ v ∈ l, v ∈ l.foldl (pick R) T ∨ ∃ y ∈ l.foldl (pick R) T, R y v := by
  induction l with
  | nil => intro T v hv; simp at hv
  | cons a l ih =>
    intro T v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have hsub := subset_foldl (R := R) l (pick R T v)
      by_cases h : ∃ t ∈ T, R t v
      · obtain ⟨t, ht, hr⟩ := h
        exact Or.inr ⟨t, hsub ((subset_pick T v) ht), hr⟩
      · left
        apply hsub
        unfold pick
        rw [if_neg h]
        exact mem_insert_self _ _
    · exact ih _ v hv

/-- Visiting all the vertices in any order gives an independent dominating set. -/
theorem greedy_ids (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) {l : List α}
    (hl : ∀ v, v ∈ l) : IsIDS R (greedy R l) :=
  ⟨foldl_ind hsymm hirr l ∅ (fun x hx => absurd hx (notMem_empty x)),
    fun x => foldl_dom l ∅ x (hl x)⟩

/-- If `D` is an independent dominating set whose vertices all have count `K` and the other
vertices have count below `K`, the greedy visit in order of decreasing count returns `D`. -/
theorem foldl_eq_of_top {f : α → ℕ} {D : Finset α} (hD : IsIDS R D) {K : ℕ}
    (hDK : ∀ d ∈ D, f d = K) (hxK : ∀ x, x ∉ D → f x < K) (hirr : ∀ x, ¬ R x x)
    (l : List α) :
    l.Pairwise (fun a b => f b ≤ f a) → ∀ T : Finset α, T ⊆ D → (∀ d ∈ D, d ∈ T ∨ d ∈ l) →
      l.foldl (pick R) T = D := by
  induction l with
  | nil =>
    intro _ T hTD hcov
    exact Subset.antisymm hTD fun d hd => by simpa using hcov d hd
  | cons a l ih =>
    intro hl T hTD hcov
    rw [List.pairwise_cons] at hl
    obtain ⟨hhead, hl'⟩ := hl
    simp only [List.foldl_cons]
    by_cases haD : a ∈ D
    · have hfree : ¬ ∃ t ∈ T, R t a := fun ⟨t, ht, hr⟩ => hD.1 t (hTD ht) a haD hr
      have hT' : pick R T a = insert a T := by unfold pick; rw [if_neg hfree]
      rw [hT']
      apply ih hl'
      · exact insert_subset haD hTD
      · intro d hd
        rcases hcov d hd with h | h
        · exact Or.inl (mem_insert_of_mem h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (mem_insert_self _ _)
          · exact Or.inr h
    · have hblock : ∃ t ∈ T, R t a := by
        rcases hD.2 a with h | ⟨y, hy, hr⟩
        · exact absurd h haD
        · rcases hcov y hy with hyT | hyl
          · exact ⟨y, hyT, hr⟩
          · rcases List.mem_cons.mp hyl with rfl | hyl
            · exact absurd hr (hirr _)
            · have h1 := hhead y hyl
              have h2 := hxK a haD
              have h3 := hDK y hy
              omega
      have hT' : pick R T a = T := by unfold pick; rw [if_pos hblock]
      rw [hT']
      apply ih hl' T hTD
      intro d hd
      rcases hcov d hd with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd hd haD
        · exact Or.inr h

end Greedy

section Sorted

variable {α : Type*} [Fintype α]

/-- The vertices listed by decreasing count. -/
noncomputable def sortedList (f : α → ℕ) : List α :=
  (univ : Finset α).toList.mergeSort fun a b => decide (f b ≤ f a)

theorem mem_sortedList (f : α → ℕ) (v : α) : v ∈ sortedList f := by
  unfold sortedList
  rw [List.mem_mergeSort]
  simp

theorem pairwise_sortedList (f : α → ℕ) :
    (sortedList f).Pairwise (fun a b => f b ≤ f a) := by
  have := List.pairwise_mergeSort (le := fun a b => decide (f b ≤ f a))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (univ : Finset α).toList
  unfold sortedList
  exact this.imp (by intro a b h; simpa using h)

/-- The decoder: visit the vertices by decreasing count `f` and take a vertex when none of its
neighbors has been taken. -/
noncomputable def decode (R : α → α → Prop) (f : α → ℕ) : Finset α := greedy R (sortedList f)

/-- The decoder returns an independent dominating set. -/
theorem decode_ids {R : α → α → Prop} (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (f : α → ℕ) : IsIDS R (decode R f) :=
  greedy_ids hsymm hirr (mem_sortedList f)

/-- The decoder returns `D` when the vertices of `D` have the largest count `K` and the other
vertices have count below `K`. -/
theorem decode_eq_of_top {R : α → α → Prop} (hirr : ∀ x, ¬ R x x) {f : α → ℕ} {D : Finset α}
    (hD : IsIDS R D) {K : ℕ} (hDK : ∀ d ∈ D, f d = K) (hxK : ∀ x, x ∉ D → f x < K) :
    decode R f = D :=
  foldl_eq_of_top hD hDK hxK hirr _ (pairwise_sortedList f) ∅ (fun x hx => absurd hx (notMem_empty x))
    (fun d _ => Or.inr (mem_sortedList f d))

end Sorted

section Occurrences

variable {V : Type*} [Fintype V] {k : ℕ} {A : V → V → Prop} {col : V → V → Fin (k + 3)}

/-- The number of copies of `v` in `S`. -/
noncomputable def count (S : Finset (V × Fin (k + 3))) (v : V) : ℕ :=
  (univ.filter fun c : Fin (k + 3) => (v, c) ∈ S).card

/-- The copies of the vertices of `D`. -/
noncomputable def copies (D : Finset V) : Finset (V × Fin (k + 3)) := univ.filter fun x => x.1 ∈ D

theorem count_copies {D : Finset V} {S : Finset (V × Fin (k + 3))} (hS : copies D ⊆ S) {d : V}
    (hd : d ∈ D) : count S d = k + 3 := by
  unfold count
  have : (univ.filter fun c : Fin (k + 3) => (d, c) ∈ S) = univ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact hS (by simp [copies, hd])
  rw [this]
  simp

theorem fin_three_distinct (j : Fin (k + 3)) :
    ({j - 1, j, j + 1} : Finset (Fin (k + 3))).card = 3 := by
  have n1 : (j - 1 : Fin (k + 3)) ≠ j := fin_pred_ne j
  have n2 : (j + 1 : Fin (k + 3)) ≠ j := fin_ne_succ j
  have n3 : (j - 1 : Fin (k + 3)) ≠ j + 1 := fin_pred_ne_succ j
  rw [card_insert_of_notMem, card_pair n2.symm]
  simp [n1, n3]

/-- A vertex with a neighbor `w` in `D` has at most `k` copies in an independent set containing the
copies of `D`: the copies of colors `j - 1`, `j` and `j + 1` are adjacent to copies of `w`. -/
theorem count_le_of_neighbor (h : EdgeColored A col) {D : Finset V}
    {S : Finset (V × Fin (k + 3))} (hS : copies D ⊆ S) (hind : IsInd (occ A col) S) {w x : V}
    (hw : w ∈ D) (hwx : A w x) : count S x ≤ k := by
  set j := col w x with hj
  have h1 : (w, j) ∈ S := hS (by simp [copies, hw])
  have h2 : (w, j - 1) ∈ S := hS (by simp [copies, hw])
  have sub : (univ.filter fun c : Fin (k + 3) => (x, c) ∈ S) ⊆
      univ \ ({j - 1, j, j + 1} : Finset (Fin (k + 3))) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hind _ h2 _ hc (occ_prev hwx hj.symm)
    · rintro rfl
      exact hind _ h1 _ hc (occ_same hwx hj.symm)
    · rintro rfl
      exact hind _ h1 _ hc (occ_next h hwx hj.symm)
  unfold count
  calc (univ.filter fun c : Fin (k + 3) => (x, c) ∈ S).card
      ≤ (univ \ ({j - 1, j, j + 1} : Finset (Fin (k + 3)))).card := card_le_card sub
    _ = k := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, fin_three_distinct]
        omega

/-- The decoder inverts the lift: if `S` is an independent set of the occurrence graph containing
all the copies of an independent dominating set `D` of `G`, the decoder returns `D`. -/
theorem decode_lift (h : EdgeColored A col) {D : Finset V} (hD : IsIDS A D)
    {S : Finset (V × Fin (k + 3))} (hS : copies D ⊆ S) (hind : IsInd (occ A col) S) :
    decode A (count S) = D := by
  refine decode_eq_of_top (K := k + 3) h.irrefl hD (fun d hd => count_copies hS hd) ?_
  intro x hx
  rcases hD.2 x with hxD | ⟨w, hw, hwx⟩
  · exact absurd hxD hx
  · have := count_le_of_neighbor h hS hind hw hwx
    omega

/-- Every independent set of the occurrence graph containing the copies of `D` lies in an
independent dominating set that contains them. -/
theorem exists_lift (h : EdgeColored A col) {D : Finset V} (hD : IsIDS A D) :
    ∃ S : Finset (V × Fin (k + 3)), copies D ⊆ S ∧ IsIDS (occ A col) S := by
  have hcop : IsInd (occ A col) (copies D) := by
    intro x hx y hy hxy
    simp only [copies, mem_filter, mem_univ, true_and] at hx hy
    exact hD.1 _ hx _ hy (occ_adj h hxy)
  exact exists_ids_extending (R := occ A col) (fun x y hxy => occ_symm h hxy) (occ_irrefl h) hcop

end Occurrences

end Mids
