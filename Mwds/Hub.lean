module

public import Mwds.Hitting
public import Mwds.Random

@[expose] public section

/-!
# The incidence graph with a hub

For a family `F` of nonempty sets of points, the graph has a vertex for every point, a vertex for
every demand `i` joined to the points of `F i`, a vertex `h` joined to all points, and a leaf at
`h`. If no set of at most `K` points meets all the sets `F i`, every dominating set has at least
`K + 2` vertices (`hub_lower`). If `T` meets all of them, `T` and `h` dominate (`hub_upper`).
With `random_system_asymp` this gives the dominating numbers of the random incidence graphs of the
paper (`random_hub`).
-/

open Finset
open scoped Classical

namespace Mwds

section Hub

variable {X ι : Type*}

/-- The vertices: points, demands, and the two extra vertices `h` (`false`) and its leaf (`true`). -/
abbrev HV (X ι : Type*) := X ⊕ ι ⊕ Bool

/-- The edges of the incidence graph with a hub. -/
def hubRel (F : ι → Finset X) : HV X ι → HV X ι → Prop
  | Sum.inl x, Sum.inr (Sum.inl i) => x ∈ F i
  | Sum.inr (Sum.inl i), Sum.inl x => x ∈ F i
  | Sum.inl _, Sum.inr (Sum.inr false) => True
  | Sum.inr (Sum.inr false), Sum.inl _ => True
  | Sum.inr (Sum.inr false), Sum.inr (Sum.inr true) => True
  | Sum.inr (Sum.inr true), Sum.inr (Sum.inr false) => True
  | _, _ => False

theorem hubRel_symm (F : ι → Finset X) : ∀ a b, hubRel F a b → hubRel F b a := by
  rintro (x | i | (_ | _)) (y | j | (_ | _)) h <;> simp_all [hubRel]

variable [Fintype X] [Fintype ι]

theorem hub_lower (F : ι → Finset X) (hne : ∀ i, (F i).Nonempty) (K : ℕ)
    (hmiss : ∀ Z : Finset X, Z.card ≤ K → ∃ i, Disjoint Z (F i)) {D : Finset (HV X ι)}
    (hD : IsDom (hubRel F) D) : K + 2 ≤ D.card := by
  letI : DecidableEq (HV X ι) := fun a b => Classical.propDecidable (a = b)
  let X' : Finset (HV X ι) := univ.image Sum.inl
  let Y' : Finset (HV X ι) := univ.image fun i => Sum.inr (Sum.inl i)
  have hXY : Disjoint X' Y' := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨i, _, h⟩ := mem_image.mp hb
    cases h
  have hY : ∀ y ∈ Y', (∃ x, hubRel F y x) ∧ ∀ x, hubRel F y x → x ∈ X' := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne i
      exact ⟨Sum.inl x, hx⟩
    · rintro (x | j | b) h
      · exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
      · exact absurd h (by simp [hubRel])
      · exact absurd h (by cases b <;> simp [hubRel])
  have hmissG : ∀ Z ⊆ X', Z.card ≤ K → ∃ y ∈ Y', Disjoint Z (nbr (hubRel F) X' y) := by
    intro Z hZ hZc
    let Z0 : Finset X := univ.filter fun x => Sum.inl x ∈ Z
    have hZ0 : Z = Z0.image Sum.inl := by
      ext a
      constructor
      · intro ha
        obtain ⟨x, _, rfl⟩ := mem_image.mp (hZ ha)
        exact mem_image.mpr ⟨x, by simp [Z0, ha], rfl⟩
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        simpa [Z0] using hx
    have hc : Z0.card ≤ K := by
      rw [hZ0, card_image_of_injective _ Sum.inl_injective] at hZc
      exact hZc
    obtain ⟨i, hi⟩ := hmiss Z0 hc
    refine ⟨Sum.inr (Sum.inl i), mem_image.mpr ⟨i, mem_univ _, rfl⟩, ?_⟩
    rw [disjoint_left]
    intro a haZ hanb
    rw [hZ0] at haZ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp haZ
    have hxF : x ∈ F i := by
      have := (mem_filter.mp hanb).2
      simpa [hubRel] using this
    exact (disjoint_left.mp hi) (by simpa [Z0] using hx) hxF
  have hout' : ∀ z ∈ cnbr (hubRel F) (Sum.inr (Sum.inr true) : HV X ι), z ∉ X' ∧ z ∉ Y' := by
    intro z hz
    have hz' : z = Sum.inr (Sum.inr true) ∨ z = Sum.inr (Sum.inr false) := by
      unfold cnbr at hz
      rcases mem_insert.mp hz with h | h
      · exact Or.inl h
      · have h2 := (mem_filter.mp h).2
        rcases z with x | j | b
        · simp [hubRel] at h2
        · simp [hubRel] at h2
        · cases b
          · exact Or.inr rfl
          · simp [hubRel] at h2
    constructor
    · intro h
      obtain ⟨x, _, rfl⟩ := mem_image.mp h
      rcases hz' with h' | h' <;> cases h'
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      rcases hz' with h' | h' <;> cases h'
  have h := dom_lower (hubRel_symm F) hD hXY hY hmissG (univ : Finset Unit)
    (fun _ => (Sum.inr (Sum.inr true) : HV X ι))
    (by intro i _ j _ hij; exact absurd (Subsingleton.elim i j) hij)
    (fun _ _ z hz hzu => by
      rcases mem_union.mp hzu with h | h
      · exact (hout' z hz).1 h
      · exact (hout' z hz).2 h)
  simp only [card_univ, Fintype.card_unit] at h
  omega

theorem hub_upper (F : ι → Finset X) (T : Finset X) (hT : ∀ i, ¬ Disjoint T (F i)) :
    ∃ D : Finset (HV X ι), IsDom (hubRel F) D ∧ D.card ≤ T.card + 1 := by
  refine ⟨insert (Sum.inr (Sum.inr false)) (T.image Sum.inl), ?_, ?_⟩
  · rintro (x | i | b)
    · exact Or.inr ⟨Sum.inr (Sum.inr false), mem_insert_self _ _, by simp [hubRel]⟩
    · obtain ⟨x, hxT, hxF⟩ := not_disjoint_iff.mp (hT i)
      exact Or.inr ⟨Sum.inl x, mem_insert_of_mem (mem_image.mpr ⟨x, hxT, rfl⟩), by simpa [hubRel] using hxF⟩
    · cases b
      · exact Or.inl (mem_insert_self _ _)
      · exact Or.inr ⟨Sum.inr (Sum.inr false), mem_insert_self _ _, by simp [hubRel]⟩
  · calc (insert (Sum.inr (Sum.inr false) : HV X ι) (T.image Sum.inl)).card ≤ (T.image Sum.inl).card + 1 :=
          card_insert_le _ _
      _ ≤ T.card + 1 := Nat.add_le_add_right card_image_le _

end Hub

section Random

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The two bounds on the dominating numbers of the hub graph of a good system. -/
theorem hub_of_good (q N K : ℕ) (U : Finset X) (hq : 1 ≤ q) (ys : Fin N → Finset X)
    (hys : ∀ i, ys i ⊆ U ∧ (ys i).card = q ^ 2)
    (hmiss : ∀ Z ⊆ U, Z.card ≤ K → ∃ i, Disjoint Z (ys i))
    (hT : ∃ T ⊆ U, T.card ≤ q ^ 2 ∧ ∀ i, ¬ Disjoint T (ys i)) :
    (∀ D : Finset (HV X (Fin N)), IsDom (hubRel ys) D → K + 2 ≤ D.card) ∧
      ∃ D : Finset (HV X (Fin N)), IsDom (hubRel ys) D ∧ D.card ≤ q ^ 2 + 1 := by
  classical
  obtain ⟨T, _, hTc, hT⟩ := hT
  refine ⟨fun D hD => ?_, ?_⟩
  · have hne : ∀ i, (ys i).Nonempty := by
      intro i
      apply Finset.card_pos.mp
      rw [(hys i).2]
      positivity
    have hmiss' : ∀ Z : Finset X, Z.card ≤ K → ∃ i, Disjoint Z (ys i) := by
      intro Z hZ
      have hZU : Z ∩ U ⊆ U := Finset.inter_subset_right
      obtain ⟨i, hi⟩ := hmiss (Z ∩ U) hZU ((Finset.card_le_card Finset.inter_subset_left).trans hZ)
      refine ⟨i, ?_⟩
      rw [Finset.disjoint_left]
      intro a haZ haY
      exact (Finset.disjoint_left.mp hi) (Finset.mem_inter.mpr ⟨haZ, (hys i).1 haY⟩) haY
    exact hub_lower ys hne _ hmiss' hD
  · obtain ⟨D, hD, hc⟩ := hub_upper ys T hT
    exact ⟨D, hD, hc.trans (Nat.add_le_add_right hTc 1)⟩

/-- The random incidence graphs of the paper: the hub graph of the system given by
`random_system_asymp` has every dominating set of size at least `q * s / 8 + 2`, and a
dominating set of size at most `q ^ 2 + 1`. -/
theorem random_hub (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hN : 10000 ≤ N) (hNe : (N : ℝ) < Real.exp q)
    (hNs : (q ^ 3 + 1) ^ (4 * s) ≤ N) :
    ∃ ys : Fin N → Finset X, (∀ i, ys i ⊆ U ∧ (ys i).card = q ^ 2) ∧
      (∀ D : Finset (HV X (Fin N)), IsDom (hubRel ys) D → q * s / 8 + 2 ≤ D.card) ∧
      ∃ D : Finset (HV X (Fin N)), IsDom (hubRel ys) D ∧ D.card ≤ q ^ 2 + 1 := by
  obtain ⟨ys, hys, hmiss, hT⟩ := random_system_asymp q s N U hU hq hs hN hNe hNs
  exact ⟨ys, hys, hub_of_good q N _ U (by omega) ys hys hmiss hT⟩

open scoped Classical in
open MeasureTheory in
/-- With `N` independent uniform `q²`-subsets of `U` as demands, the hub graph fails the bounds
`q s / 8 + 2 ≤ γ ≤ q² + 1` with probability at most `1 / (4 N^(1/12))`. -/
theorem random_hub_prob (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hN : 10000 ≤ N) (hNe : (N : ℝ) < Real.exp q)
    (hNs : (q ^ 3 + 1) ^ (4 * s) ≤ N)
    [Nonempty ↥(powersetCard (q ^ 2) U)] [MeasurableSpace ↥(powersetCard (q ^ 2) U)]
    [DiscreteMeasurableSpace ↥(powersetCard (q ^ 2) U)] :
    (Measure.pi fun _ : Fin N => unif ↥(powersetCard (q ^ 2) U))
        {ω | ¬ ((∀ D : Finset (HV X (Fin N)), IsDom (hubRel fun i => (ω i).1) D →
              q * s / 8 + 2 ≤ D.card) ∧
          ∃ D : Finset (HV X (Fin N)), IsDom (hubRel fun i => (ω i).1) D ∧ D.card ≤ q ^ 2 + 1)}
      ≤ ENNReal.ofReal (1 / (4 * (N : ℝ) ^ ((1 : ℝ) / 12))) := by
  refine le_trans (measure_mono ?_) (random_system_asymp_prob q s N U hU hq hs hN hNe hNs)
  intro ω hω hgood
  apply hω
  exact hub_of_good q N _ U (by omega) (fun i => (ω i).1)
    (fun i => ⟨(mem_powersetCard.mp (ω i).2).1, (mem_powersetCard.mp (ω i).2).2⟩) hgood.1 hgood.2.1

open scoped Classical in
open MeasureTheory in
/-- The Bonferroni price `λ_C` of the hub graph (with `p_Y = 1`) is at least `q s / 8 + 2` except
with probability at most `1 / (4 N^(1/12))`. -/
theorem random_lam_prob (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hN : 10000 ≤ N) (hNe : (N : ℝ) < Real.exp q)
    (hNs : (q ^ 3 + 1) ^ (4 * s) ≤ N)
    [Nonempty ↥(powersetCard (q ^ 2) U)] [MeasurableSpace ↥(powersetCard (q ^ 2) U)]
    [DiscreteMeasurableSpace ↥(powersetCard (q ^ 2) U)] :
    (Measure.pi fun _ : Fin N => unif ↥(powersetCard (q ^ 2) U))
        {ω | ¬ (q * s / 8 + 2 ≤
          lamBonf U (fun i => (ω i).1) 1 s (Fintype.card (HV X (Fin N))))}
      ≤ ENNReal.ofReal (1 / (4 * (N : ℝ) ^ ((1 : ℝ) / 12))) := by
  refine le_trans (measure_mono ?_) (random_system_asymp_prob q s N U hU hq hs hN hNe hNs)
  intro ω hω hgood
  apply hω
  obtain ⟨hKq, _, _⟩ := asymp_basic q s N U hU hq hs hN hNe hNs
  have hcard : N ≤ Fintype.card (HV X (Fin N)) := by
    simp [HV, Fintype.card_sum]
    omega
  have hpow : (U.card + 1) ^ s ≤ Fintype.card (HV X (Fin N)) := by
    rw [hU]
    have : (q ^ 3 + 1) ^ s ≤ (q ^ 3 + 1) ^ (4 * s) :=
      Nat.pow_le_pow_right (by positivity) (by omega)
    omega
  have hKU : q * s / 8 ≤ U.card := by
    rw [hU]
    have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have := lamBonf_ge U (fun i => (ω i).1) 1 s (Fintype.card (HV X (Fin N))) s (q * s / 8) hs le_rfl
    hKU hpow hgood.2.2
  omega

open scoped Classical in
/-- Lemma `bonf` for the hub graph: if the test passes, every dominating set has at least `K + 2`
vertices. -/
theorem hub_bonf (q N s K : ℕ) (U : Finset X) (hq : 1 ≤ q) (hN : 0 < N) (hs : Odd s)
    (hKU : K ≤ U.card) (hsU : s ≤ U.card) (ys : Fin N → Finset X)
    (hys : ∀ i, ys i ⊆ U ∧ (ys i).card = q ^ 2) (hok : bonfOK U ys s K)
    (D : Finset (HV X (Fin N))) (hD : IsDom (hubRel ys) D) : K + 2 ≤ D.card := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmiss : ∀ Z ⊆ U, Z.card ≤ K → ∃ i, Disjoint Z (ys i) := by
    intro Z hZU hZ
    have hcoe : ∀ T ⊆ U, ∀ j, T.card = j → pT ys T = (cover (univ : Finset (Fin N)) ys T : ℝ) / N :=
      fun _ _ _ _ => rfl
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
  have hne : ∀ i, (ys i).Nonempty := by
    intro i
    apply Finset.card_pos.mp
    rw [(hys i).2]
    positivity
  have hmiss' : ∀ Z : Finset X, Z.card ≤ K → ∃ i, Disjoint Z (ys i) := by
    intro Z hZ
    obtain ⟨i, hi⟩ := hmiss (Z ∩ U) Finset.inter_subset_right
      ((Finset.card_le_card Finset.inter_subset_left).trans hZ)
    refine ⟨i, ?_⟩
    rw [Finset.disjoint_left]
    intro a haZ haY
    exact (Finset.disjoint_left.mp hi) (Finset.mem_inter.mpr ⟨haZ, (hys i).1 haY⟩) haY
  exact hub_lower ys hne _ hmiss' hD

end Random

end Mwds
