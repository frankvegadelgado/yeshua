module

public import Mwds.Domination

@[expose] public section

/-!
# The colored expansion of a graph

Let `A` be a graph on `V` with a proper edge coloring `col` by the colors `0, …, d - 1`. The
expansion `B_χ(G)` has the vertices `(u, j, s, i)` with `u ∈ V`, a color `j`, a side `s` (`false`
for the vertices `L`, `true` for the vertices `R`) and an index `i < 4`: for every `u` and `j` a
copy `A_{u,j}` of `K_{4,4}` with the vertices `L_i(u,j)` and `R_i(u,j)`, from which the edge
`L_0 R_0` is deleted. The edge `R_0(u,j) L_0(u,j+1)` joins consecutive colors. For every edge
`u - v` of color `j` and `i ∈ {1, 2}`, the edges `L_i(u,j) R_i(u,j)` and `L_i(v,j) R_i(v,j)` are
replaced by `L_i(u,j) R_i(v,j)` and `L_i(v,j) R_i(u,j)`.

Every edge joins an `L`-vertex to an `R`-vertex. Every dominating set of `B_χ(G)` meets every
block, and the minimum size of a dominating set is `2 n d` (`gamma_expansion`). For every
dominating set `D`, the owners of the vertices of `D` are all the vertices of `G`
(`owners_univ`), and `n ≤ (Δ + 1) |S|` for every dominating set `S` of a graph of maximum degree
`Δ` (`card_le_of_dom`).
-/

open scoped Classical

namespace Mwds

section Expansion

/-- The vertices of the expansion: the owner, the color, the side and the index. -/
@[ext] structure Vtx (V : Type*) (d : ℕ) where
  own : V
  col : Fin d
  side : Bool
  idx : Fin 4

/-- `Vtx V d` is equivalent to `V × Fin d × Bool × Fin 4`. -/
def Vtx.equiv (V : Type*) (d : ℕ) : Vtx V d ≃ V × Fin d × Bool × Fin 4 where
  toFun x := (x.own, x.col, x.side, x.idx)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {V : Type*} [Fintype V] {d : ℕ} : Fintype (Vtx V d) :=
  Fintype.ofEquiv _ (Vtx.equiv V d).symm

variable {V : Type*} {d : ℕ} (A : V → V → Prop) (col : V → V → Fin d)

/-- A symmetric loopless relation `A` with a symmetric proper edge coloring `col`. -/
structure EdgeColored : Prop where
  symm : ∀ u v, A u v → A v u
  irrefl : ∀ u, ¬ A u u
  col_symm : ∀ u v, col u v = col v u
  proper : ∀ u v w, A u v → A u w → col u v = col u w → v = w

/-- The block `A_{u,j}` is paired when `u` has an edge of color `j`. -/
def Paired (u : V) (j : Fin d) : Prop := ∃ v, A u v ∧ col u v = j

/-- The edges of the expansion: the edges inside a block, the edges between consecutive colors, and
the exchanged edges. -/
def bexp (x y : Vtx V d) : Prop :=
  (x.own = y.own ∧ x.col = y.col ∧ x.side ≠ y.side ∧ ¬ (x.idx = 0 ∧ y.idx = 0) ∧
    ¬ (x.idx = y.idx ∧ (x.idx = 1 ∨ x.idx = 2) ∧ Paired A col x.own x.col)) ∨
  (x.own = y.own ∧ x.side = true ∧ y.side = false ∧ x.idx = 0 ∧ y.idx = 0 ∧
    (y.col : ℕ) = x.col + 1) ∨
  (x.own = y.own ∧ x.side = false ∧ y.side = true ∧ x.idx = 0 ∧ y.idx = 0 ∧
    (x.col : ℕ) = y.col + 1) ∨
  (A x.own y.own ∧ col x.own y.own = x.col ∧ y.col = x.col ∧ x.side ≠ y.side ∧
    x.idx = y.idx ∧ (x.idx = 1 ∨ x.idx = 2))

variable {A col}

theorem bexp_symm (h : EdgeColored A col) {x y : Vtx V d} (hxy : bexp A col x y) :
    bexp A col y x := by
  unfold bexp at hxy ⊢
  rcases hxy with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩
  · refine Or.inl ⟨h1.symm, h2.symm, h3.symm, fun ⟨a, b⟩ => h4 ⟨b, a⟩, ?_⟩
    rintro ⟨a, b, c⟩
    apply h5
    refine ⟨a.symm, ?_, ?_⟩
    · rcases b with b | b
      · exact Or.inl (a ▸ b)
      · exact Or.inr (a ▸ b)
    · rw [← h1, ← h2] at c
      exact c
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h3, h2, h5, h4, h6⟩))
  · exact Or.inr (Or.inl ⟨h1.symm, h3, h2, h5, h4, h6⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨h.symm _ _ h1, ?_, ?_, h4.symm, h5.symm, ?_⟩))
    · rw [h.col_symm, h2, h3]
    · rw [h3]
    · rcases h6 with h6 | h6
      · exact Or.inl (h5 ▸ h6)
      · exact Or.inr (h5 ▸ h6)

theorem bexp_irrefl (h : EdgeColored A col) (x : Vtx V d) : ¬ bexp A col x x := by
  unfold bexp
  rintro (⟨_, _, h3, _⟩ | ⟨_, h2, h3, _⟩ | ⟨_, h2, h3, _⟩ | ⟨h1, _⟩)
  · exact h3 rfl
  · rw [h2] at h3; exact Bool.noConfusion h3
  · rw [h2] at h3; exact Bool.noConfusion h3
  · exact h.irrefl _ h1

/-- Every edge of the expansion joins an `L`-vertex to an `R`-vertex. -/
theorem bexp_side {x y : Vtx V d} (hxy : bexp A col x y) : x.side ≠ y.side := by
  unfold bexp at hxy
  rcases hxy with ⟨_, _, h3, _⟩ | ⟨_, h2, h3, _⟩ | ⟨_, h2, h3, _⟩ | ⟨_, _, _, h4, _⟩
  · exact h3
  · rw [h2, h3]; decide
  · rw [h2, h3]; decide
  · exact h4

/-- The neighbors of a vertex of index `3` are in its block, on the other side. -/
theorem nbr_of_top {z y : Vtx V d} (hz : z.idx = 3) (hy : bexp A col y z) :
    y.own = z.own ∧ y.col = z.col ∧ y.side ≠ z.side := by
  unfold bexp at hy
  rcases hy with ⟨h1, h2, h3, _⟩ | ⟨_, _, _, _, h5, _⟩ | ⟨_, _, _, _, h5, _⟩ |
    ⟨_, _, _, _, h5, h6⟩
  · exact ⟨h1, h2, h3⟩
  · rw [hz] at h5; exact absurd h5 (by decide)
  · rw [hz] at h5; exact absurd h5 (by decide)
  · rw [h5, hz] at h6; exact absurd h6 (by decide)

/-- A vertex `⟨u, j, s, 3⟩` is adjacent to every vertex of its block on the other side. -/
theorem bexp_top (u : V) (j : Fin d) (s : Bool) (i : Fin 4) :
    bexp A col ⟨u, j, !s, 3⟩ ⟨u, j, s, i⟩ := by
  left
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · cases s <;> simp
  · rintro ⟨h, _⟩; simp at h
  · rintro ⟨_, h, _⟩
    rcases h with h | h <;> simp at h

section Domination

variable {D : Finset (Vtx V d)}

/-- Every block meets a dominating set, on either side. -/
theorem block_dom (hD : IsDom (bexp A col) D) (u : V) (j : Fin d) (s : Bool) :
    ∃ y ∈ D, y.own = u ∧ y.col = j ∧ (y = ⟨u, j, s, 3⟩ ∨ y.side = !s) := by
  rcases hD ⟨u, j, s, 3⟩ with hm | ⟨y, hy, hr⟩
  · exact ⟨_, hm, rfl, rfl, Or.inl rfl⟩
  · obtain ⟨h1, h2, h3⟩ := nbr_of_top (A := A) (col := col) (z := ⟨u, j, s, 3⟩) rfl hr
    refine ⟨y, hy, h1, h2, Or.inr ?_⟩
    cases hs : y.side <;> cases s <;> simp_all

/-- The vertices of a dominating set in the block of `u` and `j`. -/
noncomputable def blk (D : Finset (Vtx V d)) (u : V) (j : Fin d) : Finset (Vtx V d) :=
  D.filter fun y => y.own = u ∧ y.col = j

theorem mem_blk {y : Vtx V d} {u : V} {j : Fin d} :
    y ∈ blk D u j ↔ y ∈ D ∧ y.own = u ∧ y.col = j := by
  unfold blk
  simp [Finset.mem_filter]

theorem blk_pos (hD : IsDom (bexp A col) D) (u : V) (j : Fin d) : 1 ≤ (blk D u j).card := by
  obtain ⟨y, hy, h1, h2, _⟩ := block_dom hD u j false
  exact Finset.card_pos.mpr ⟨y, mem_blk.mpr ⟨hy, h1, h2⟩⟩

/-- A block with a single vertex of the dominating set has this vertex of index `3`. -/
theorem blk_one (hD : IsDom (bexp A col) D) {u : V} {j : Fin d} (h1 : (blk D u j).card = 1) :
    ∃ s : Bool, blk D u j = {⟨u, j, s, 3⟩} := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  obtain ⟨y1, hy1, a1, b1, c1⟩ := block_dom hD u j false
  obtain ⟨y2, hy2, a2, b2, c2⟩ := block_dom hD u j true
  have e1 : y1 = z := by
    have : y1 ∈ blk D u j := mem_blk.mpr ⟨hy1, a1, b1⟩
    rw [hz] at this; exact Finset.mem_singleton.mp this
  have e2 : y2 = z := by
    have : y2 ∈ blk D u j := mem_blk.mpr ⟨hy2, a2, b2⟩
    rw [hz] at this; exact Finset.mem_singleton.mp this
  subst e1
  subst e2
  rcases c1 with c1 | c1
  · refine ⟨false, ?_⟩
    rw [hz, c1]
  · rcases c2 with c2 | c2
    · refine ⟨true, ?_⟩
      rw [hz, c2]
    · simp at c1 c2
      rw [c1] at c2
      exact absurd c2 (by decide)

/-- A block of a vertex without an edge of this color has at least two vertices. -/
theorem unpaired_two (h : EdgeColored A col) (hD : IsDom (bexp A col) D) {u : V} {j : Fin d}
    (hp : ¬ Paired A col u j) : 2 ≤ (blk D u j).card := by
  by_contra hlt
  have h1 : (blk D u j).card = 1 := by
    have := blk_pos hD u j
    omega
  obtain ⟨s, hs⟩ := blk_one hD h1
  rcases hD ⟨u, j, s, 1⟩ with hm | ⟨y, hy, hr⟩
  · have : (⟨u, j, s, 1⟩ : Vtx V d) ∈ blk D u j := mem_blk.mpr ⟨hm, rfl, rfl⟩
    rw [hs, Finset.mem_singleton] at this
    have := congrArg Vtx.idx this
    simp at this
  · unfold bexp at hr
    rcases hr with ⟨a1, a2, a3, _⟩ | ⟨_, _, _, _, a5, _⟩ | ⟨_, _, _, _, a5, _⟩ |
      ⟨a1, a2, a3, a4, a5, a6⟩
    · have : y ∈ blk D u j := mem_blk.mpr ⟨hy, a1, a2⟩
      rw [hs, Finset.mem_singleton] at this
      subst this
      exact a3 rfl
    · simp at a5
    · simp at a5
    · apply hp
      refine ⟨y.own, h.symm _ _ a1, ?_⟩
      rw [h.col_symm]
      exact a2.trans a3.symm

/-- If the block of `u` and `j` has a single vertex of the dominating set, the block of the
neighbor `v` of `u` along the edge of color `j` has at least three. -/
theorem paired_three (h : EdgeColored A col) (hD : IsDom (bexp A col) D) {u v : V} {j : Fin d}
    (huv : A u v) (hc : col u v = j) (h1 : (blk D u j).card = 1) : 3 ≤ (blk D v j).card := by
  obtain ⟨s, hs⟩ := blk_one hD h1
  have key : ∀ i : Fin 4, (i = 1 ∨ i = 2) → (⟨v, j, !s, i⟩ : Vtx V d) ∈ D := by
    intro i hi
    have hi3 : i ≠ 3 := by rcases hi with rfl | rfl <;> decide
    have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
    rcases hD ⟨u, j, s, i⟩ with hm | ⟨y, hy, hr⟩
    · have : (⟨u, j, s, i⟩ : Vtx V d) ∈ blk D u j := mem_blk.mpr ⟨hm, rfl, rfl⟩
      rw [hs, Finset.mem_singleton] at this
      exact absurd (congrArg Vtx.idx this) hi3
    · unfold bexp at hr
      rcases hr with ⟨a1, a2, a3, _⟩ | ⟨_, _, _, _, a5, _⟩ | ⟨_, _, _, _, a5, _⟩ |
        ⟨a1, a2, a3, a4, a5, a6⟩
      · have : y ∈ blk D u j := mem_blk.mpr ⟨hy, a1, a2⟩
        rw [hs, Finset.mem_singleton] at this
        subst this
        exact absurd rfl a3
      · simp at a5; exact absurd a5 hi0
      · simp at a5; exact absurd a5 hi0
      · have hyv : y.own = v := by
          refine (h.proper u v y.own huv (h.symm _ _ a1) ?_).symm
          rw [hc, h.col_symm u y.own, a2]
          exact a3
        have hys : y.side = !s := by
          cases hy' : y.side <;> cases s <;> simp_all
        have : y = ⟨v, j, !s, i⟩ := Vtx.ext hyv a3.symm hys a5
        rw [← this]
        exact hy
  have m1 : (⟨v, j, !s, 1⟩ : Vtx V d) ∈ blk D v j := mem_blk.mpr ⟨key 1 (Or.inl rfl), rfl, rfl⟩
  have m2 : (⟨v, j, !s, 2⟩ : Vtx V d) ∈ blk D v j := mem_blk.mpr ⟨key 2 (Or.inr rfl), rfl, rfl⟩
  have h3 : 2 < (blk D v j).card := by
    rw [Finset.two_lt_card]
    rcases hD ⟨v, j, !s, 3⟩ with hm | ⟨y, hy, hr⟩
    · have m3 : (⟨v, j, !s, 3⟩ : Vtx V d) ∈ blk D v j := mem_blk.mpr ⟨hm, rfl, rfl⟩
      refine ⟨_, m1, _, m2, _, m3, ?_, ?_, ?_⟩ <;> intro e <;>
        (have := congrArg Vtx.idx e; simp at this)
    · obtain ⟨b1, b2, b3⟩ := nbr_of_top (A := A) (col := col) (z := ⟨v, j, !s, 3⟩) rfl hr
      have m3 : y ∈ blk D v j := mem_blk.mpr ⟨hy, b1, b2⟩
      refine ⟨_, m1, _, m2, _, m3, ?_, ?_, ?_⟩
      · intro e; have := congrArg Vtx.idx e; simp at this
      · intro e
        apply b3
        rw [← e]
      · intro e
        apply b3
        rw [← e]
  omega

end Domination

section Gamma

variable [Fintype V] {D : Finset (Vtx V d)}

/-- The neighbor of `u` along the edge of color `j`, or `u` if there is none. -/
noncomputable def sig (A : V → V → Prop) (col : V → V → Fin d) (u : V) (j : Fin d) : V :=
  if h : Paired A col u j then Classical.choose h else u

theorem sig_paired {u : V} {j : Fin d} (hp : Paired A col u j) :
    A u (sig A col u j) ∧ col u (sig A col u j) = j := by
  unfold sig
  rw [dif_pos hp]
  exact Classical.choose_spec hp

theorem sig_unpaired {u : V} {j : Fin d} (hp : ¬ Paired A col u j) : sig A col u j = u := by
  unfold sig
  rw [dif_neg hp]

theorem sig_sig (h : EdgeColored A col) (u : V) (j : Fin d) :
    sig A col (sig A col u j) j = u := by
  by_cases hp : Paired A col u j
  · obtain ⟨h1, h2⟩ := sig_paired hp
    have hpv : Paired A col (sig A col u j) j :=
      ⟨u, h.symm _ _ h1, by rw [h.col_symm]; exact h2⟩
    obtain ⟨h3, h4⟩ := sig_paired hpv
    exact (h.proper _ u _ (h.symm _ _ h1) h3 (by rw [h.col_symm _ u, h2, h4])).symm
  · rw [sig_unpaired hp, sig_unpaired hp]

/-- Every block and its partner together have at least four vertices of a dominating set. -/
theorem four_le (h : EdgeColored A col) (hD : IsDom (bexp A col) D) (u : V) (j : Fin d) :
    4 ≤ (blk D u j).card + (blk D (sig A col u j) j).card := by
  by_cases hp : Paired A col u j
  · obtain ⟨h1, h2⟩ := sig_paired hp
    have p1 := blk_pos hD u j
    have p2 := blk_pos hD (sig A col u j) j
    by_cases c1 : (blk D u j).card = 1
    · have := paired_three h hD h1 h2 c1
      omega
    · by_cases c2 : (blk D (sig A col u j) j).card = 1
      · have := paired_three h hD (h.symm _ _ h1) (by rw [h.col_symm]; exact h2) c2
        omega
      · omega
  · rw [sig_unpaired hp]
    have := unpaired_two h hD hp
    omega

/-- A dominating set of the expansion has at least `2 n d` vertices. -/
theorem card_ge (h : EdgeColored A col) (hD : IsDom (bexp A col) D) :
    2 * (Fintype.card V * d) ≤ D.card := by
  have hsum : D.card = ∑ b : V × Fin d, (blk D b.1 b.2).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun y : Vtx V d => (y.own, y.col))
      (s := D) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [this]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold blk
    congr 1
    ext y
    simp [Prod.ext_iff]
  set c : V × Fin d → ℕ := fun b => (blk D b.1 b.2).card with hc
  set τ : V × Fin d → V × Fin d := fun b => (sig A col b.1 b.2, b.2) with hτdef
  have hτ : Function.Involutive τ := fun b => Prod.ext (sig_sig h b.1 b.2) rfl
  have hperm : ∑ b, c (τ b) = ∑ b, c b := Equiv.sum_comp hτ.toPerm c
  have h4 : ∑ _b : V × Fin d, 4 ≤ ∑ b, (c b + c (τ b)) :=
    Finset.sum_le_sum fun b _ => four_le h hD b.1 b.2
  rw [Finset.sum_add_distrib, hperm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul] at h4
  rw [hsum]
  show 2 * (Fintype.card V * d) ≤ ∑ b, c b
  omega

/-- The vertices `L_3` and `R_3` of every block form a dominating set with `2 n d` vertices. -/
theorem exists_dom (A : V → V → Prop) (col : V → V → Fin d) :
    ∃ D : Finset (Vtx V d), IsDom (bexp A col) D ∧ D.card = 2 * (Fintype.card V * d) := by
  let f : V × Fin d × Bool → Vtx V d := fun p => ⟨p.1, p.2.1, p.2.2, 3⟩
  have hf : Function.Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
    have e1 := congrArg Vtx.own e
    have e2 := congrArg Vtx.col e
    have e3 := congrArg Vtx.side e
    simp only [f] at e1 e2 e3
    rw [e1, e2, e3]
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro x
    right
    exact ⟨⟨x.own, x.col, !x.side, 3⟩, Finset.mem_image.mpr ⟨(x.own, x.col, !x.side),
      Finset.mem_univ _, rfl⟩, bexp_top x.own x.col x.side x.idx⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring

/-- The minimum size of a dominating set of the expansion is `2 n d`. -/
theorem gamma_expansion (h : EdgeColored A col) :
    (∀ D : Finset (Vtx V d), IsDom (bexp A col) D → 2 * (Fintype.card V * d) ≤ D.card) ∧
      ∃ D : Finset (Vtx V d), IsDom (bexp A col) D ∧ D.card = 2 * (Fintype.card V * d) :=
  ⟨fun _ hD => card_ge h hD, exists_dom A col⟩

/-- Every dominating set of the expansion has a vertex owned by every vertex of the graph. -/
theorem owners_univ (hd : 0 < d) (hD : IsDom (bexp A col) D) (u : V) : ∃ y ∈ D, y.own = u := by
  obtain ⟨y, hy, h1, _⟩ := block_dom hD u ⟨0, hd⟩ false
  exact ⟨y, hy, h1⟩

end Gamma

end Expansion

end Mwds
