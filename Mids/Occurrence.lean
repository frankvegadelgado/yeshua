module

public import Mathlib
public import yeshua.Basic

@[expose] public section

/-!
# The occurrence graph of a graph with a proper edge colouring

Let `G` be a graph with a proper edge colouring by `Δ = k + 3` colours `0, …, Δ - 1`, where
`Δ ≥ 3`. Every vertex `u` gets the vertices `(u, c)`, one for each colour `c`. The edges of the
occurrence graph `B(G)` are

* `(u, c) - (v, c)` when `u - v` is an edge of colour `c`;
* `(u, d + 1) - (v, d)` when `u - v` is an edge of colour `d`, the colours being taken modulo `Δ`;
* `(u, d - 1) - (v, d - 1)` when `u - v` is an edge of colour `d`.

If `G` is bipartite, so is `B(G)`, its vertices have degree at most `4`, and exactly `4` when every
vertex has an edge of each colour.
-/

open scoped Classical

namespace yeshua

section Occurrence

variable {V : Type*} [Fintype V] {k : ℕ} (A : V → V → Prop) (col : V → V → Fin (k + 3))

/-- A symmetric loopless relation `A` with a symmetric proper edge colouring `col`. -/
structure EdgeColored : Prop where
  symm : ∀ u v, A u v → A v u
  irrefl : ∀ u, ¬ A u u
  col_symm : ∀ u v, col u v = col v u
  proper : ∀ u v w, A u v → A u w → col u v = col u w → v = w

/-- The edges of the occurrence graph. -/
def occ (x y : V × Fin (k + 3)) : Prop :=
  (A x.1 y.1 ∧ col x.1 y.1 = x.2 ∧ y.2 = x.2) ∨
  (A x.1 y.1 ∧ col x.1 y.1 = y.2 ∧ x.2 = y.2 + 1) ∨
  (A y.1 x.1 ∧ col y.1 x.1 = x.2 ∧ y.2 = x.2 + 1) ∨
  (A x.1 y.1 ∧ col x.1 y.1 = x.2 + 1 ∧ y.2 = x.2)

variable {A col}

variable {w u : V} {j : Fin (k + 3)}

theorem occ_symm (h : EdgeColored A col) {x y : V × Fin (k + 3)} (hxy : occ A col x y) :
    occ A col y x := by
  unfold occ at hxy ⊢
  rcases hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h.symm _ _ h1, by rw [h.col_symm, h2, h3], h3.symm⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h.symm _ _ h1, by rw [h.col_symm, h2, h3], h3.symm⟩))

theorem occ_irrefl (h : EdgeColored A col) (x : V × Fin (k + 3)) : ¬ occ A col x x := by
  unfold occ
  rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h.irrefl _ h1

/-- If `G` is bipartite, so is the occurrence graph. -/
theorem occ_bipartite {side : V → Bool} (hside : ∀ u v, A u v → side u ≠ side v)
    {x y : V × Fin (k + 3)} (hxy : occ A col x y) : side x.1 ≠ side y.1 := by
  unfold occ at hxy
  rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hside _ _ h1
  · exact hside _ _ h1
  · exact (hside _ _ h1).symm
  · exact hside _ _ h1

theorem card_occ_vertices : Fintype.card (V × Fin (k + 3)) = (k + 3) * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- The neighbours of `u` along edges of colour `c`. -/
noncomputable def S (A : V → V → Prop) (col : V → V → Fin (k + 3)) (u : V) (c : Fin (k + 3)) :
    Finset V :=
  Finset.univ.filter (fun v => A u v ∧ col u v = c)

theorem card_S_le (h : EdgeColored A col) (u : V) (c : Fin (k + 3)) :
    (S A col u c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v hv w hw
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
  exact h.proper u v w hv.1 hw.1 (hv.2.trans hw.2.symm)

theorem mem_S {u v : V} {c : Fin (k + 3)} : v ∈ S A col u c ↔ A u v ∧ col u v = c := by
  simp [S]

theorem fin_ne_succ (c : Fin (k + 3)) : c + 1 ≠ c := by
  intro h
  have h1 : (1 : Fin (k + 3)) = 0 := by
    have := congrArg (fun z => z - c) h
    simpa using this
  simpa using congrArg Fin.val h1

theorem fin_pred_ne (c : Fin (k + 3)) : c - 1 ≠ c := by
  intro h
  exact fin_ne_succ (c - 1) (by rw [sub_add_cancel]; exact h.symm)

theorem fin_pred_ne_succ (c : Fin (k + 3)) : c - 1 ≠ c + 1 := by
  intro h
  have h' : c + (1 + 1) = c + 0 := by
    calc c + (1 + 1) = c + 1 + 1 := (add_assoc _ _ _).symm
      _ = c - 1 + 1 := by rw [h]
      _ = c + 0 := by rw [sub_add_cancel, add_zero]
  have h2 : (1 + 1 : Fin (k + 3)) = 0 := add_left_cancel h'
  have h3 := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one, Fin.val_zero] at h3
  have : (1 + 1) % (k + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  omega

/-- Every vertex of the occurrence graph has degree at most `4`. -/
theorem occ_deg_le (h : EdgeColored A col) (x : V × Fin (k + 3)) :
    (Finset.univ.filter (fun y => occ A col x y)).card ≤ 4 := by
  obtain ⟨u, c⟩ := x
  have hS := card_S_le h u
  have hsub : Finset.univ.filter (fun y => occ A col (u, c) y) ⊆
      (S A col u c).image (fun v => (v, c)) ∪ (S A col u (c - 1)).image (fun v => (v, c - 1)) ∪
      (S A col u c).image (fun v => (v, c + 1)) ∪
      (S A col u (c + 1)).image (fun v => (v, c)) := by
    intro y hy
    obtain ⟨v, d⟩ := y
    have hy' := (Finset.mem_filter.1 hy).2
    unfold occ at hy'
    simp only [Finset.mem_union, Finset.mem_image, mem_S]
    rcases hy' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only at h1 h2 h3
      subst h3
      exact Or.inl (Or.inl (Or.inl ⟨v, ⟨h1, h2⟩, rfl⟩))
    · simp only at h1 h2 h3
      have hd : d = c - 1 := by rw [h3]; exact (add_sub_cancel_right d 1).symm
      subst hd
      exact Or.inl (Or.inl (Or.inr ⟨v, ⟨h1, h2⟩, rfl⟩))
    · simp only at h1 h2 h3
      subst h3
      exact Or.inl (Or.inr ⟨v, ⟨h.symm _ _ h1, by rw [h.col_symm]; exact h2⟩, rfl⟩)
    · simp only at h1 h2 h3
      subst h3
      exact Or.inr ⟨v, ⟨h1, h2⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  have c1 : ∀ (a d : Fin (k + 3)), ((S A col u a).image (fun v => (v, d))).card ≤ 1 :=
    fun a d => (Finset.card_image_le).trans (hS a)
  have u1 := Finset.card_union_le ((S A col u c).image (fun v => (v, c)) ∪
      (S A col u (c - 1)).image (fun v => (v, c - 1)) ∪ (S A col u c).image (fun v => (v, c + 1)))
    ((S A col u (c + 1)).image (fun v => (v, c)))
  have u2 := Finset.card_union_le ((S A col u c).image (fun v => (v, c)) ∪
      (S A col u (c - 1)).image (fun v => (v, c - 1))) ((S A col u c).image (fun v => (v, c + 1)))
  have u3 := Finset.card_union_le ((S A col u c).image (fun v => (v, c)))
      ((S A col u (c - 1)).image (fun v => (v, c - 1)))
  have := c1 c c; have := c1 (c - 1) (c - 1); have := c1 c (c + 1); have := c1 (c + 1) c
  omega

/-- If every vertex has an edge of each colour (as in a `Δ`-regular graph with a proper `Δ`-edge
colouring), every vertex of the occurrence graph has degree exactly `4`. -/
theorem occ_deg_eq (h : EdgeColored A col) (hfull : ∀ u c, ∃ v, A u v ∧ col u v = c)
    (x : V × Fin (k + 3)) : (Finset.univ.filter (fun y => occ A col x y)).card = 4 := by
  obtain ⟨u, c⟩ := x
  obtain ⟨w1, h1a, h1c⟩ := hfull u c
  obtain ⟨w2, h2a, h2c⟩ := hfull u (c - 1)
  obtain ⟨w3, h3a, h3c⟩ := hfull u (c + 1)
  have hsub : ({(w1, c), (w2, c - 1), (w1, c + 1), (w3, c)} : Finset (V × Fin (k + 3))) ⊆
      Finset.univ.filter (fun y => occ A col (u, c) y) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold occ
    rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨h1a, h1c, rfl⟩
    · exact Or.inr (Or.inl ⟨h2a, h2c, by simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm _ _ h1a, by rw [h.col_symm]; exact h1c, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h3a, h3c, rfl⟩))
  have hne : w1 ≠ w3 := fun e => by
    subst e
    have := h1c.symm.trans h3c
    exact fin_ne_succ c this.symm
  have hcard : ({(w1, c), (w2, c - 1), (w1, c + 1), (w3, c)} : Finset (V × Fin (k + 3))).card
      = 4 := by
    have n1 : (c - 1 : Fin (k + 3)) ≠ c := fin_pred_ne c
    have n2 : (c + 1 : Fin (k + 3)) ≠ c := fin_ne_succ c
    have n3 : (c - 1 : Fin (k + 3)) ≠ c + 1 := fin_pred_ne_succ c
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [n2, n3.symm]
    · simp [n1.symm, n3, hne]
    · simp [n1.symm, n2.symm, hne]
  exact le_antisymm (occ_deg_le h _) (hcard ▸ Finset.card_le_card hsub)

/-- The occurrence graph of a bipartite graph of maximum degree at most `Δ = k + 3`, given a proper
edge colouring by `Δ` colours (which exists by König's theorem), is loopless, bipartite, and has
all degrees at most `4`. -/
theorem occ_bounded_bipartite (h : EdgeColored A col) {side : V → Bool}
    (hside : ∀ u v, A u v → side u ≠ side v) :
    (∀ x : V × Fin (k + 3), ¬ occ A col x x) ∧
    (∀ x y : V × Fin (k + 3), occ A col x y → occ A col y x ∧ side x.1 ≠ side y.1) ∧
    (∀ x : V × Fin (k + 3), (Finset.univ.filter (fun y => occ A col x y)).card ≤ 4) :=
  ⟨occ_irrefl h, fun _ _ hxy => ⟨occ_symm h hxy, occ_bipartite hside hxy⟩, occ_deg_le h⟩

/-- Every edge of the occurrence graph joins copies of adjacent vertices of `G`. -/
theorem occ_adj (h : EdgeColored A col) {x y : V × Fin (k + 3)} (hxy : occ A col x y) :
    A x.1 y.1 := by
  unfold occ at hxy
  rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · exact h1
  · exact h.symm _ _ h1
  · exact h1

/-- The copies of `w` and `u` of the color `j` of the edge `w - u` are adjacent. -/
theorem occ_same (hw : A w u) (hc : col w u = j) : occ A col (w, j) (u, j) :=
  Or.inl ⟨hw, hc, rfl⟩

/-- The copy `(w, j)` is adjacent to `(u, j + 1)` when `w - u` has color `j`. -/
theorem occ_next (h : EdgeColored A col) (hw : A w u) (hc : col w u = j) :
    occ A col (w, j) (u, j + 1) :=
  Or.inr (Or.inr (Or.inl ⟨h.symm _ _ hw, by rw [h.col_symm]; exact hc, rfl⟩))

/-- The copy `(w, j - 1)` is adjacent to `(u, j - 1)` when `w - u` has color `j`. -/
theorem occ_prev (hw : A w u) (hc : col w u = j) : occ A col (w, j - 1) (u, j - 1) :=
  Or.inr (Or.inr (Or.inr ⟨hw, by rw [sub_add_cancel]; exact hc, rfl⟩))

/-- Ratio `4`: an independent set of the occurrence graph has at most `4` times the vertices of
every dominating set. In particular every maximal independent set is a `4`-approximation of the
minimum independent dominating set. -/
theorem occ_ratio_four (h : EdgeColored A col) {M S : Finset (V × Fin (k + 3))}
    (hM : IsInd (occ A col) M) (hS : IsDom (occ A col) S) : M.card ≤ 4 * S.card :=
  ind_card_le (by norm_num) (fun v => occ_deg_le h v) hM hS

/-- A dominating set of the occurrence graph has at least a fifth of its vertices. -/
theorem occ_card_le_five (h : EdgeColored A col) {S : Finset (V × Fin (k + 3))}
    (hS : IsDom (occ A col) S) : Fintype.card (V × Fin (k + 3)) ≤ 5 * S.card :=
  card_le_of_dom (Δ := 4) (fun v => occ_deg_le h v) hS

end Occurrence

end yeshua
