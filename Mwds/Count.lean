module

public import Mwds.Hitting
public import Mwds.Lambda

@[expose] public section

/-!
# The three terms of `λ_C`

Let `R` be a symmetric graph, `D` a dominating set, `Y` a class of vertices of degree `r`, and
`X` the union of their open neighborhoods.

* `count_lower`, `count_pack` (Lemma `count`): `|D ∩ (X ∪ Y)| ≥ m - s`, where `m = |X|`,
  `δ = C(m,r) - M`, `M` is the number of distinct neighborhoods and `s` is the largest `j ≤ m`
  with `C(j,r) ≤ δ`; with `p` disjoint closed neighborhoods outside `X ∪ Y`, `|D| ≥ m - s + p`.
* `bonf_lower` (Lemma `bonf`): if the test `bonfOK` passes, `|D| ≥ K + 1 + p`.
* `sides_lower` (equation `sides`): `|D| ≥ s_C`.
-/

open Finset
open scoped Classical

namespace Mwds

section Count

variable {α : Type*} [Fintype α] {R : α → α → Prop}

/-- The number `s` of equation `missing`. -/
noncomputable def sMiss (R : α → α → Prop) (X Y : Finset α) (r : ℕ) : ℕ :=
  Nat.findGreatest (fun j => j.choose r ≤ X.card.choose r - (Y.image (nbr R X)).card) X.card

theorem count_lower (hsym : ∀ x y, R x y → R y x) {D : Finset α} (hD : IsDom R D) {X Y : Finset α}
    (hXY : Disjoint X Y) (hY : ∀ y ∈ Y, (∃ x, R y x) ∧ ∀ x, R y x → x ∈ X) {r : ℕ}
    (hr : ∀ y ∈ Y, (nbr R X y).card = r) :
    X.card - sMiss R X Y r ≤ (D ∩ (X ∪ Y)).card := by
  obtain ⟨T, hTX, hTc, hT⟩ := dom_hits hsym hD hXY hY
  set W := X \ T with hW
  set F := Y.image (nbr R X) with hF
  have hFsub : F ⊆ powersetCard r X := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨filter_subset _ _, hr y hy⟩
  have hWsub : powersetCard r W ⊆ powersetCard r X :=
    powersetCard_mono (sdiff_subset)
  have hdisj : Disjoint F (powersetCard r W) := by
    rw [Finset.disjoint_left]
    intro s hs hsW
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    have hsub := (mem_powersetCard.mp hsW).1
    apply hT y hy
    rw [Finset.disjoint_left]
    intro a haT haN
    exact (mem_sdiff.mp (hsub haN)).2 haT
  have hcard : F.card + (powersetCard r W).card ≤ (powersetCard r X).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hFsub hWsub)
  rw [card_powersetCard, card_powersetCard] at hcard
  have hWc : W.card = X.card - T.card := card_sdiff_of_subset hTX
  have hP : W.card.choose r ≤ X.card.choose r - F.card := by omega
  have hle : W.card ≤ X.card := card_le_card sdiff_subset
  have hs : W.card ≤ sMiss R X Y r := Nat.le_findGreatest hle hP
  have hTX' : T.card ≤ X.card := card_le_card hTX
  omega

theorem count_pack (hsym : ∀ x y, R x y → R y x) {D : Finset α} (hD : IsDom R D) {X Y : Finset α}
    (hXY : Disjoint X Y) (hY : ∀ y ∈ Y, (∃ x, R y x) ∧ ∀ x, R y x → x ∈ X) {r : ℕ}
    (hr : ∀ y ∈ Y, (nbr R X y).card = r) {ι : Type*} (s : Finset ι) (v : ι → α)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => cnbr R (v i))
    (hout : ∀ i ∈ s, ∀ z ∈ cnbr R (v i), z ∉ X ∪ Y) :
    X.card - sMiss R X Y r + s.card ≤ D.card :=
  dom_pack hsym hD (count_lower hsym hD hXY hY hr) s v hdisj hout

variable {X : Type*} [DecidableEq X]

/-- If the test of Lemma `bonf` passes, every `K`-set of points misses some demand. -/
theorem bonf_miss {N : ℕ} (hN : 0 < N) (U : Finset X) (ys : Fin N → Finset X) (s K : ℕ)
    (hs : Odd s) (hKU : K ≤ U.card) (hok : bonfOK U ys s K) :
    ∀ Z ⊆ U, Z.card ≤ K → ∃ i, Disjoint Z (ys i) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro Z hZU hZ
  obtain ⟨y, _, hy⟩ := exists_uncovered_le_real (univ : Finset (Fin N)) ys U K s hs
    (fun j => N * aj U ys j)
    (by
      intro j hj he T hTU hTc
      have hne : (powersetCard j U).Nonempty := ⟨T, mem_powersetCard.mpr ⟨hTU, hTc⟩⟩
      have h1 : aj U ys j ≤ pT ys T := by
        unfold aj
        rw [dif_pos hne, if_pos he]
        exact Finset.inf'_le _ (mem_powersetCard.mpr ⟨hTU, hTc⟩)
      have := mul_le_mul_of_nonneg_left h1 hN'.le
      unfold pT at this
      rwa [mul_div_cancel₀ _ hN'.ne'] at this)
    (by
      intro j hj ho T hTU hTc
      have hne : (powersetCard j U).Nonempty := ⟨T, mem_powersetCard.mpr ⟨hTU, hTc⟩⟩
      have h1 : pT ys T ≤ aj U ys j := by
        unfold aj
        rw [dif_pos hne, if_neg (Nat.not_even_iff_odd.mpr ho)]
        exact Finset.le_sup' _ (mem_powersetCard.mpr ⟨hTU, hTc⟩)
      have := mul_le_mul_of_nonneg_left h1 hN'.le
      unfold pT at this
      rwa [mul_div_cancel₀ _ hN'.ne'] at this)
    (by
      have : ∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * (N * aj U ys j) =
          N * ∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * aj U ys j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [this]; exact mul_pos hN' hok)
    hKU Z hZU hZ
  exact ⟨y, hy⟩

end Count

section Bonf

variable {α : Type*} [Fintype α] {R : α → α → Prop}

/-- Lemma `bonf` for a class `Y`: the demands `nbr R X (f i)` are indexed by `f : Fin N → Y`
(onto `Y`). If the test passes, `|D| ≥ K + 1 + p`. -/
theorem bonf_lower (hsym : ∀ x y, R x y → R y x) {D : Finset α} (hD : IsDom R D) {X Y : Finset α}
    (hXY : Disjoint X Y) (hY : ∀ y ∈ Y, (∃ x, R y x) ∧ ∀ x, R y x → x ∈ X)
    {N : ℕ} (hN : 0 < N) (f : Fin N → α) (hf : ∀ i, f i ∈ Y) (hsurj : ∀ y ∈ Y, ∃ i, f i = y)
    (s K : ℕ) (hs : Odd s) (hKX : K ≤ X.card) (hok : bonfOK X (fun i => nbr R X (f i)) s K)
    {ι : Type*} (p : Finset ι) (v : ι → α)
    (hdisj : (p : Set ι).PairwiseDisjoint fun i => cnbr R (v i))
    (hout : ∀ i ∈ p, ∀ z ∈ cnbr R (v i), z ∉ X ∪ Y) :
    K + 1 + p.card ≤ D.card := by
  have hmiss := bonf_miss hN X (fun i => nbr R X (f i)) s K hs hKX hok
  refine dom_lower hsym hD hXY hY ?_ p v hdisj hout
  intro Z hZ hZc
  obtain ⟨i, hi⟩ := hmiss Z hZ hZc
  exact ⟨f i, hf i, hi⟩

/-- Equation `sides`: with `a = |X0|`, `b = |Y0|` and maximum degree `d`, the least `i + j` with
`a ≤ i + d j` and `b ≤ d i + j`. -/
noncomputable def sC (a b d : ℕ) : ℕ :=
  sInf {n | ∃ i j, i + j = n ∧ a ≤ i + d * j ∧ b ≤ d * i + j}

theorem sides_lower {D : Finset α} (hD : IsDom R D) {X0 Y0 : Finset α} (hXY : Disjoint X0 Y0) {d : ℕ}
    (hbX : ∀ x ∈ X0, ∀ y, R y x → y ∈ Y0) (hbY : ∀ y ∈ Y0, ∀ x, R x y → x ∈ X0)
    (hdX : ∀ x ∈ X0, (Y0.filter (R x)).card ≤ d) (hdY : ∀ y ∈ Y0, (X0.filter (R y)).card ≤ d) :
    X0.card ≤ (D ∩ X0).card + (D ∩ Y0).card * d ∧
      Y0.card ≤ (D ∩ Y0).card + (D ∩ X0).card * d ∧
      sC X0.card Y0.card d ≤ D.card := by
  have h1 : X0.card ≤ (D ∩ X0).card + (D ∩ Y0).card * d := by
    have hsub : X0 ⊆ (D ∩ X0) ∪ (D ∩ Y0).biUnion (fun y => X0.filter (R y)) := by
      intro x hx
      rcases hD x with h | ⟨y, hyD, hyx⟩
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨h, hx⟩))
      · refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨y, mem_inter.mpr ⟨hyD, hbX x hx y hyx⟩, ?_⟩))
        exact mem_filter.mpr ⟨hx, hyx⟩
    calc X0.card ≤ ((D ∩ X0) ∪ (D ∩ Y0).biUnion (fun y => X0.filter (R y))).card := card_le_card hsub
      _ ≤ (D ∩ X0).card + ((D ∩ Y0).biUnion (fun y => X0.filter (R y))).card := card_union_le _ _
      _ ≤ (D ∩ X0).card + (D ∩ Y0).card * d :=
          Nat.add_le_add_left (card_biUnion_le_card_mul _ _ d fun y hy => hdY y (mem_inter.mp hy).2) _
  have h2 : Y0.card ≤ (D ∩ Y0).card + (D ∩ X0).card * d := by
    have hsub : Y0 ⊆ (D ∩ Y0) ∪ (D ∩ X0).biUnion (fun x => Y0.filter (R x)) := by
      intro y hy
      rcases hD y with h | ⟨x, hxD, hxy⟩
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨h, hy⟩))
      · refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨hxD, hbY y hy x hxy⟩, ?_⟩))
        exact mem_filter.mpr ⟨hy, hxy⟩
    calc Y0.card ≤ ((D ∩ Y0) ∪ (D ∩ X0).biUnion (fun x => Y0.filter (R x))).card := card_le_card hsub
      _ ≤ (D ∩ Y0).card + ((D ∩ X0).biUnion (fun x => Y0.filter (R x))).card := card_union_le _ _
      _ ≤ (D ∩ Y0).card + (D ∩ X0).card * d :=
          Nat.add_le_add_left (card_biUnion_le_card_mul _ _ d fun x hx => hdX x (mem_inter.mp hx).2) _
  refine ⟨h1, h2, ?_⟩
  have hmem : (D ∩ X0).card + (D ∩ Y0).card ∈
      {n | ∃ i j, i + j = n ∧ X0.card ≤ i + d * j ∧ Y0.card ≤ d * i + j} :=
    ⟨(D ∩ X0).card, (D ∩ Y0).card, rfl, by linarith [mul_comm d (D ∩ Y0).card],
      by linarith [mul_comm d (D ∩ X0).card]⟩
  refine (Nat.sInf_le hmem).trans ?_
  have hd : Disjoint (D ∩ X0) (D ∩ Y0) := Disjoint.mono inter_subset_right inter_subset_right hXY
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

end Bonf

end Mwds
