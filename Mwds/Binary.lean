module

public import Mwds.Domination
public import Mwds.Expansion

@[expose] public section

/-!
# Binary weights, a lift and a decoder

Let `A0` be a dominating set of `A` and `b` an integer with `1 ≤ b ≤ γ(A)`. Let `U` be a set of `b`
vertices of `A` and let `j1` be the first color. The weight of a vertex of the expansion is `1` on
`C_u = N[L_3(u, j1)]` for `u ∈ U` and on `L_2(u, j1)` for every `u`, and `0` elsewhere (`bw`).
The set `Z` of the vertices of index `0` dominates the expansion with weight `b`, and every
dominating set has weight at least `b`. The lift sends `S` to `Z`, the vertices `L_1(u, j1)` for
`u ∈ S` and the vertices `L_2(u, j1)` for `|S| - b` vertices `u`; its weight is `|S|`. The decoder
sends `D` to `{u : L_1(u, j1) ∈ D}` if this set dominates `A` and has at most `w(D)` vertices, and to
`A0` otherwise. It satisfies `|P(D)| ≤ (|A0| / b) w(D)` and `P(L(S)) = S` (`binary`).
-/

open scoped Classical

namespace Mwds

section Binary

variable {V : Type*} [Fintype V] {d : ℕ} {A : V → V → Prop} {col : V → V → Fin d}

/-- The first color. -/
def j1 (hd : 0 < d) : Fin d := ⟨0, hd⟩

/-- The vertices of weight one. -/
def inW (hd : 0 < d) (U : Finset V) (x : Vtx V d) : Prop :=
  x.col = j1 hd ∧ ((x.own ∈ U ∧ (x.side = true ∨ x.idx = 3)) ∨ (x.side = false ∧ x.idx = 2))

/-- The binary weights. -/
noncomputable def bw (hd : 0 < d) (U : Finset V) (x : Vtx V d) : ℝ :=
  if inW hd U x then 1 else 0

theorem bw_nonneg (hd : 0 < d) (U : Finset V) (x : Vtx V d) : 0 ≤ bw hd U x := by
  unfold bw; split_ifs <;> norm_num

theorem bw_binary (hd : 0 < d) (U : Finset V) (x : Vtx V d) : bw hd U x = 0 ∨ bw hd U x = 1 := by
  unfold bw; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The vertices of index `0`. -/
noncomputable def zset (V : Type*) [Fintype V] (d : ℕ) : Finset (Vtx V d) :=
  Finset.univ.filter fun x => x.idx = 0

theorem mem_zset {x : Vtx V d} : x ∈ zset V d ↔ x.idx = 0 := by
  unfold zset; simp

/-- The vertices of index `0` dominate the expansion. -/
theorem zset_dom : IsDom (bexp A col) (zset V d) := by
  intro x
  by_cases hx : x.idx = 0
  · exact Or.inl (mem_zset.mpr hx)
  · right
    refine ⟨⟨x.own, x.col, !x.side, 0⟩, mem_zset.mpr rfl, ?_⟩
    left
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · cases h : x.side <;> simp
    · rintro ⟨_, h⟩; exact hx h
    · rintro ⟨h, _⟩; exact hx h.symm

/-- Every dominating set of the expansion has weight at least `|U|`. -/
theorem dom_weight (hd : 0 < d) (U : Finset V) {D : Finset (Vtx V d)}
    (hD : IsDom (bexp A col) D) : (U.card : ℝ) ≤ wt (bw hd U) D := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
  · simpa using wt_nonneg (bw_nonneg hd ∅) D
  haveI : Nonempty (Vtx V d) := ⟨⟨u0, j1 hd, false, 0⟩⟩
  have key : ∀ u ∈ U, ∃ y ∈ D, inW hd U y ∧ y.own = u := by
    intro u hu
    rcases hD ⟨u, j1 hd, false, 3⟩ with hm | ⟨y, hy, hr⟩
    · exact ⟨_, hm, ⟨rfl, Or.inl ⟨hu, Or.inr rfl⟩⟩, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := nbr_of_top (A := A) (col := col) (z := ⟨u, j1 hd, false, 3⟩) rfl hr
      refine ⟨y, hy, ⟨h2, Or.inl ⟨?_, Or.inl ?_⟩⟩, h1⟩
      · rw [h1]; exact hu
      · cases hs : y.side
        · exact absurd hs h3
        · rfl
  choose! f hfD hfW hfo using key
  have hinj : Set.InjOn f (U : Set V) := by
    intro u hu v hv e
    rw [← hfo u hu, ← hfo v hv, e]
  have hsub : U.image f ⊆ D := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact hfD u hu
  calc (U.card : ℝ) = ((U.image f).card : ℝ) := by rw [Finset.card_image_of_injOn hinj]
    _ = ∑ x ∈ U.image f, bw hd U x := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        unfold bw
        rw [if_pos (hfW u hu)]
        simp
    _ ≤ wt (bw hd U) D := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => bw_nonneg hd U x)

/-- The vertices `R_0(u, j1)`, `u ∈ U`, are the vertices of index `0` of weight one. -/
theorem zset_wt (hd : 0 < d) (U : Finset V) : wt (bw hd U) (zset V d) = U.card := by
  have hset : (zset V d).filter (inW hd U) = U.image fun u => (⟨u, j1 hd, true, 0⟩ : Vtx V d) := by
    ext x
    simp only [Finset.mem_filter, mem_zset, Finset.mem_image]
    constructor
    · rintro ⟨h0, hc, hw⟩
      rcases hw with ⟨hu, hs | hs⟩ | ⟨_, hs⟩
      · exact ⟨x.own, hu, Vtx.ext rfl hc.symm hs.symm h0.symm⟩
      · rw [h0] at hs; exact absurd hs (by decide)
      · rw [h0] at hs; exact absurd hs (by decide)
    · rintro ⟨u, hu, rfl⟩
      exact ⟨rfl, rfl, Or.inl ⟨hu, Or.inl rfl⟩⟩
  have hinj : Function.Injective fun u : V => (⟨u, j1 hd, true, 0⟩ : Vtx V d) := by
    intro u v e
    exact congrArg Vtx.own e
  unfold wt bw
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hset,
    Finset.card_image_of_injective _ hinj]

/-- The set of the vertices `L_1(u, j1)`, `u ∈ S`. -/
noncomputable def l1set (hd : 0 < d) (S : Finset V) : Finset (Vtx V d) :=
  S.image fun u => ⟨u, j1 hd, false, 1⟩

/-- The set of the vertices `L_2(u, j1)`, `u ∈ F`. -/
noncomputable def l2set (hd : 0 < d) (F : Finset V) : Finset (Vtx V d) :=
  F.image fun u => ⟨u, j1 hd, false, 2⟩

/-- The lift. -/
noncomputable def liftset (hd : 0 < d) (F : Finset V → Finset V) (S : Finset V) : Finset (Vtx V d) :=
  zset V d ∪ l1set hd S ∪ l2set hd (F S)

/-- The weight of the lift is `b + |F S|`. -/
theorem liftset_wt (hd : 0 < d) (U : Finset V) (F : Finset V → Finset V) (S : Finset V) :
    wt (bw hd U) (liftset hd F S) = U.card + (F S).card := by
  have hd1 : Disjoint (zset V d) (l1set hd S) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx'
    have := mem_zset.mp hx
    simp at this
  have hd2 : Disjoint (zset V d ∪ l1set hd S) (l2set hd (F S)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx'
    rcases Finset.mem_union.mp hx with h | h
    · have := mem_zset.mp h
      simp at this
    · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
      have := congrArg Vtx.idx hv
      simp at this
  unfold liftset wt
  rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have h1 : ∑ x ∈ l1set hd S, bw hd U x = 0 := by
    unfold l1set
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    unfold bw inW
    rw [if_neg]
    rintro ⟨_, ⟨_, h | h⟩ | ⟨_, h⟩⟩ <;> simp at h
  have h2 : ∑ x ∈ l2set hd (F S), bw hd U x = (F S).card := by
    unfold l2set
    have hinj : Function.Injective fun u : V => (⟨u, j1 hd, false, 2⟩ : Vtx V d) := by
      intro u v e
      exact congrArg Vtx.own e
    rw [Finset.sum_image (fun u _ v _ e => hinj e)]
    have : ∀ u ∈ F S, bw hd U (⟨u, j1 hd, false, 2⟩ : Vtx V d) = 1 := by
      intro u _
      unfold bw
      rw [if_pos]
      exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    rw [Finset.sum_congr rfl this]
    simp
  have h3' : ∑ x ∈ zset V d, bw hd U x = U.card := zset_wt hd U
  rw [h1, h2, h3']
  push_cast
  ring

/-- The set of the owners of the vertices `L_1(u, j1)` of `D`. -/
noncomputable def tset (hd : 0 < d) (D : Finset (Vtx V d)) : Finset V :=
  Finset.univ.filter fun u => (⟨u, j1 hd, false, 1⟩ : Vtx V d) ∈ D

theorem tset_lift (hd : 0 < d) (F : Finset V → Finset V) (S : Finset V) :
    tset hd (liftset hd F S) = S := by
  ext u
  unfold tset liftset l1set l2set zset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((h | ⟨v, hv, e⟩) | ⟨v, _, e⟩)
    · simp at h
    · have : v = u := congrArg Vtx.own e
      rw [← this]; exact hv
    · have := congrArg Vtx.idx e
      simp at this
  · intro hu
    exact Or.inl (Or.inr ⟨u, hu, rfl⟩)

/-- The decoder. -/
noncomputable def pdec (hd : 0 < d) (A0 : Finset V) (w : Vtx V d → ℝ)
    (D : Finset (Vtx V d)) : Finset V :=
  if IsDom A (tset hd D) ∧ ((tset hd D).card : ℝ) ≤ wt w D then tset hd D else A0

theorem isDom_mono {α : Type*} {R : α → α → Prop} {Z D : Finset α} (hZ : IsDom R Z)
    (hsub : Z ⊆ D) : IsDom R D := by
  intro x
  rcases hZ x with h | ⟨y, hy, hr⟩
  · exact Or.inl (hsub h)
  · exact Or.inr ⟨y, hsub hy, hr⟩

/-- Binary weights, a lift with `w(L(S)) = |S|` and a decoder with `P(L(S)) = S`. -/
theorem binary (hd : 0 < d) {A0 : Finset V} (hA0 : IsDom A A0) {b : ℕ} (hb1 : 1 ≤ b)
    (hb : ∀ S, IsDom A S → b ≤ S.card) :
    ∃ (w : Vtx V d → ℝ) (L : Lift A (bexp A col) w 1)
      (P : Decoder A (bexp A col) w ((A0.card : ℝ) / b)),
      (∀ x, w x = 0 ∨ w x = 1) ∧
      (∃ Z, IsDom (bexp A col) Z ∧ wt w Z = b) ∧
      (∀ D, IsDom (bexp A col) D → (b : ℝ) ≤ wt w D) ∧
      (∀ S, IsDom A S → wt w (L.toFun S) = S.card ∧ P.toFun (L.toFun S) = S) := by
  have hbA0 : b ≤ A0.card := hb A0 hA0
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V)) (n := b) (hbA0.trans (Finset.card_le_univ A0))
  have hFex : ∀ S : Finset V, ∃ F : Finset V, F.card = S.card - b := fun S =>
    let ⟨F, _, hF⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := S.card - b) ((Nat.sub_le _ _).trans (Finset.card_le_univ S))
    ⟨F, hF⟩
  choose F hF using hFex
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hdomw : ∀ D, IsDom (bexp A col) D → (b : ℝ) ≤ wt (bw hd U) D := fun D hD => by
    have := dom_weight (A := A) (col := col) hd U hD
    rwa [hU] at this
  have hratio : (1 : ℝ) ≤ (A0.card : ℝ) / b := by
    rw [le_div_iff₀ hbpos, one_mul]; exact_mod_cast hbA0
  refine ⟨bw hd U, ⟨liftset hd F, ?_, ?_⟩, ⟨pdec (A := A) hd A0 (bw hd U), ?_, ?_⟩,
    bw_binary hd U, ⟨zset V d, zset_dom, by rw [zset_wt, hU]⟩, hdomw, ?_⟩
  · intro S _
    exact isDom_mono zset_dom (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  · intro S hS
    have h := liftset_wt hd U F S
    have hS' := hb S hS
    unfold wt at h ⊢
    rw [h, hU, hF S, Nat.cast_sub hS']
    simp
  · intro D _
    unfold pdec
    split_ifs with h
    · exact h.1
    · exact hA0
  · intro D hD
    unfold pdec
    have h0 := wt_nonneg (bw_nonneg hd U) D
    have h1 := hdomw D hD
    split_ifs with h
    · calc ((tset hd D).card : ℝ) ≤ wt (bw hd U) D := h.2
        _ = 1 * wt (bw hd U) D := (one_mul _).symm
        _ ≤ ((A0.card : ℝ) / b) * wt (bw hd U) D := mul_le_mul_of_nonneg_right hratio h0
    · calc (A0.card : ℝ) = ((A0.card : ℝ) / b) * b := by field_simp
        _ ≤ ((A0.card : ℝ) / b) * wt (bw hd U) D :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro S hS
    have hw : wt (bw hd U) (liftset hd F S) = S.card := by
      have h := liftset_wt hd U F S
      have hS' := hb S hS
      unfold wt at h ⊢
      rw [h, hU, hF S, Nat.cast_sub hS']
      simp
    refine ⟨hw, ?_⟩
    show pdec hd A0 (bw hd U) (liftset hd F S) = S
    unfold pdec
    rw [tset_lift, if_pos]
    exact ⟨hS, by rw [hw]⟩

end Binary

end Mwds
