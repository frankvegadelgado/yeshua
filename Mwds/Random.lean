module

public import Mwds.Bonferroni
public import Mwds.Lambda
public import Mwds.Ideal
public import Mwds.IdealBounds
public import Mwds.Concentration
public import Mwds.Greedy

@[expose] public section

/-!
# Random demands: the certificate and the greedy cover

Let `U` be a set of `q³` points and `4 ≤ q`. For `s` odd and `K ≤ q s / 8`, the truncated
inclusion-exclusion sum for the complete system of `q²`-subsets of `U` is at least
`0.85 exp (-s / 4)` (`ideal_certificate`). Assume `N` draws of `q²`-subsets of `U` are given with
all frequencies of the sets of at most `s` points within `ε` of the complete system, and that the
number of such sets and `ε` satisfy the two inequalities `ha` and `hb`. Some `N` demands then have
no set of at most `K` points that meets all of them, and `q²` points meet all of them
(`random_system`). The existence of the draws follows from `exists_concentrated`. This is
Proposition `randomcert` of the paper, without the asymptotic choice of `s`, `K` and `ε`.
-/

open Finset

namespace Mwds

section Random

variable {X : Type*} [DecidableEq X]

theorem ideal_certificate (q s K : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hs1 : 1 ≤ s) (hKq : K ≤ q ^ 2) (hKs : (K : ℝ) ≤ q * s / 8)
    (hsq : s + 1 ≤ q ^ 2) :
    (0.85 : ℝ) * Real.exp (-(s : ℝ) / 4) ≤
      ∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) *
        ((((q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)) := by
  have hKU : K ≤ U.card := by rw [hU]; nlinarith [Nat.zero_le K, show 0 < q by omega]
  obtain ⟨Z, hZU, hZc⟩ := Finset.exists_subset_card_eq hKU
  have hle : s + 1 ≤ q ^ 2 := hsq
  have hup := ideal_upper U Z (q ^ 2) (s + 1) hZU (hs.add_one) hle
  rw [hZc, hU] at hup
  have hC : (0 : ℝ) < ((q ^ 3).choose (q ^ 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.pow_le_pow_right (by omega) (by omega))
  have hupR : (((q ^ 3 - K).choose (q ^ 2) : ℕ) : ℝ) ≤
      ∑ j ∈ range (s + 1 + 1), (-1 : ℝ) ^ j * ((K.choose j * (q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ) := by
    exact_mod_cast hup
  rw [sum_range_succ, hs.add_one.neg_one_pow, one_mul] at hupR
  have hmiss := miss_ge_exp q s K hq hKq hKs
  have htail := tail_bound q s K hq hsq hKs
  have htail2 := tail_le_exp s hs1
  have hdiv : ∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) *
        ((((q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)) =
      (∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * ((K.choose j * (q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ)) /
        ((q ^ 3).choose (q ^ 2) : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hdiv]
  have h1 : (((q ^ 3 - K).choose (q ^ 2) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ) ≤
      ((∑ j ∈ range (s + 1), (-1 : ℝ) ^ j *
          ((K.choose j * (q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ)) +
        ((K.choose (s + 1) * (q ^ 3 - (s + 1)).choose (q ^ 2 - (s + 1)) : ℕ) : ℝ)) /
        ((q ^ 3).choose (q ^ 2) : ℝ) :=
    div_le_div_of_nonneg_right hupR hC.le
  rw [add_div] at h1
  have h2 : ((K.choose (s + 1) * (q ^ 3 - (s + 1)).choose (q ^ 2 - (s + 1)) : ℕ) : ℝ) /
      ((q ^ 3).choose (q ^ 2) : ℝ) = (K.choose (s + 1) : ℝ) *
        ((((q ^ 3 - (s + 1)).choose (q ^ 2 - (s + 1)) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)) := by
    push_cast; ring
  rw [h2] at h1
  nlinarith [h1, hmiss, htail, htail2]


open scoped Classical in
/-- If all frequencies are within `ε` of the complete system and the certificate holds, the test of
Lemma `bonf` passes with the true minima and maxima. -/
theorem bonfOK_of_freq (q s K N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hs1 : 1 ≤ s) (hKq : K ≤ q ^ 2) (hKs : (K : ℝ) ≤ q * s / 8) (hsq : s + 1 ≤ q ^ 2)
    (hN : 0 < N) {ε : ℝ}
    (hb : ε * ∑ j ∈ range (s + 1), (K.choose j : ℝ) < 0.85 * Real.exp (-(s : ℝ) / 4))
    (ys : Fin N → Finset X)
    (hfreq : ∀ T ⊆ U, T.card ≤ s →
      |((cover (univ : Finset (Fin N)) ys T : ℕ) : ℝ) / N -
        (((q ^ 3 - T.card).choose (q ^ 2 - T.card) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)| < ε) :
    bonfOK U ys s K := by
  have hcert := ideal_certificate q s K U hU hq hs hs1 hKq hKs hsq
  have hsU : s ≤ U.card := by
    rw [hU]
    have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hterm : ∀ j ∈ range (s + 1),
      (-1 : ℝ) ^ j * (K.choose j : ℝ) *
          ((((q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)) -
        ε * (K.choose j : ℝ) ≤ (-1 : ℝ) ^ j * (K.choose j : ℝ) * aj U ys j := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hne : (powersetCard j U).Nonempty := powersetCard_nonempty.mpr (hjs.trans hsU)
    have hKc : (0 : ℝ) ≤ K.choose j := Nat.cast_nonneg _
    unfold aj
    rw [dif_pos hne]
    rcases Nat.even_or_odd j with he | ho
    · rw [if_pos he, he.neg_one_pow]
      have : (((q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ) - ε ≤
          (powersetCard j U).inf' hne (pT ys) := by
        apply Finset.le_inf'
        intro T hT
        obtain ⟨hTU, hTc⟩ := mem_powersetCard.mp hT
        have h := hfreq T hTU (by omega)
        rw [hTc] at h
        unfold pT
        linarith [(abs_lt.mp h).1]
      nlinarith [mul_le_mul_of_nonneg_left this hKc]
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]
      have : (powersetCard j U).sup' hne (pT ys) ≤
          (((q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ) + ε := by
        apply Finset.sup'_le
        intro T hT
        obtain ⟨hTU, hTc⟩ := mem_powersetCard.mp hT
        have h := hfreq T hTU (by omega)
        rw [hTc] at h
        unfold pT
        linarith [(abs_lt.mp h).2]
      nlinarith [mul_le_mul_of_nonneg_left this hKc]
  unfold bonfOK
  refine lt_of_lt_of_le ?_ (sum_le_sum hterm)
  rw [sum_sub_distrib, ← mul_sum]
  linarith

open scoped Classical in
open MeasureTheory in
/-- The part of `random_system` that does not use probability: if `ys` are `N` subsets of `q²`
points of `U` whose frequencies of the sets of at most `s` points are within `ε` of the complete
system, there is no set of at most `K` points that meets all of them, and `q²` points meet all
of them. -/
theorem random_core (q s K N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hs1 : 1 ≤ s) (hKq : K ≤ q ^ 2) (hKs : (K : ℝ) ≤ q * s / 8) (hsq : s + 1 ≤ q ^ 2)
    (hN : 0 < N) (hNe : (N : ℝ) < Real.exp q) {ε : ℝ}
    (hb : ε * ∑ j ∈ range (s + 1), (K.choose j : ℝ) < 0.85 * Real.exp (-(s : ℝ) / 4))
    (ys : Fin N → Finset X) (hys : ∀ i, ys i ∈ powersetCard (q ^ 2) U)
    (hfreq : ∀ T ⊆ U, T.card ≤ s →
      |((cover (univ : Finset (Fin N)) ys T : ℕ) : ℝ) / N -
        (((q ^ 3 - T.card).choose (q ^ 2 - T.card) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)| < ε) :
    GoodSys q s K U ys := by
  let c : ℕ → ℝ := fun j => (((q ^ 3 - j).choose (q ^ 2 - j) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)
  let a : ℕ → ℝ := fun j => if Even j then N * (c j - ε) else N * (c j + ε)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcert := ideal_certificate q s K U hU hq hs hs1 hKq hKs hsq
  have hpos : 0 < ∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * a j := by
    have hterm : ∀ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * a j =
        N * ((-1 : ℝ) ^ j * (K.choose j : ℝ) * c j - ε * (K.choose j : ℝ)) := by
      intro j _
      rcases Nat.even_or_odd j with he | ho
      · simp only [a, if_pos he, he.neg_one_pow]; ring
      · simp only [a, if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]; ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, ← mul_sum]
    apply mul_pos hN'
    simp only [c] at hcert ⊢
    linarith
  have hKU : K ≤ U.card := by rw [hU]; nlinarith [Nat.zero_le K, show 0 < q by omega]
  have hcover_even : ∀ j ≤ s, Even j → ∀ T ⊆ U, T.card = j →
      a j ≤ (cover (univ : Finset (Fin N)) ys T : ℝ) := by
    intro j hj he T hTU hTc
    have h := hfreq T hTU (by omega)
    rw [hTc] at h
    have h' := (abs_lt.mp h).1
    simp only [a, if_pos he]
    have : N * (c j - ε) ≤ N * ((cover (univ : Finset (Fin N)) ys T : ℝ) / N) :=
      mul_le_mul_of_nonneg_left (by simp only [c]; linarith) hN'.le
    rw [mul_div_cancel₀ _ hN'.ne'] at this
    exact this
  have hcover_odd : ∀ j ≤ s, Odd j → ∀ T ⊆ U, T.card = j →
      (cover (univ : Finset (Fin N)) ys T : ℝ) ≤ a j := by
    intro j hj ho T hTU hTc
    have h := hfreq T hTU (by omega)
    rw [hTc] at h
    have h' := (abs_lt.mp h).2
    simp only [a, if_neg (Nat.not_even_iff_odd.mpr ho)]
    have : N * ((cover (univ : Finset (Fin N)) ys T : ℝ) / N) ≤ N * (c j + ε) :=
      mul_le_mul_of_nonneg_left (by simp only [c]; linarith) hN'.le
    rw [mul_div_cancel₀ _ hN'.ne'] at this
    exact this
  refine ⟨fun Z hZU hZ => ?_, ?_, bonfOK_of_freq q s K N U hU hq hs hs1 hKq hKs hsq hN hb ys hfreq⟩
  · obtain ⟨y, _, hy⟩ := exists_uncovered_le_real (univ : Finset (Fin N)) ys U K s
      hs a hcover_even hcover_odd hpos hKU Z hZU hZ
    exact ⟨y, hy⟩
  · obtain ⟨T, hTU, hTc, hT⟩ := greedy_q q (by omega) (univ : Finset (Fin N)) ys U hU
      (fun i _ => mem_powersetCard.mp (hys i)) (by simpa using hNe)
    exact ⟨T, hTU, hTc, fun i => hT i (mem_univ i)⟩

open scoped Classical in
/-- The set of demands containing a fixed set `t` of points, among all `r`-subsets of `U`. -/
def Ev (U : Finset X) (r s : ℕ) (t : ↥((range (s + 1)).sigma (fun j => powersetCard j U))) :
    Finset ↥(powersetCard r U) :=
  univ.filter (fun y => t.1.2 ⊆ y.1)

open scoped Classical in
theorem freq_of_Ev (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hsq : s + 1 ≤ q ^ 2) {ε : ℝ}
    (ω : Fin N → ↥(powersetCard (q ^ 2) U))
    (hω : ∀ t : ↥((range (s + 1)).sigma (fun j => powersetCard j U)),
      |(∑ i, ind (Ev U (q ^ 2) s t) (ω i)) / N - ((Ev U (q ^ 2) s t).card : ℝ) /
        Fintype.card ↥(powersetCard (q ^ 2) U)| < ε) :
    ∀ T ⊆ U, T.card ≤ s →
      |((cover (univ : Finset (Fin N)) (fun i => (ω i).1) T : ℕ) : ℝ) / N -
        (((q ^ 3 - T.card).choose (q ^ 2 - T.card) : ℕ) : ℝ) / ((q ^ 3).choose (q ^ 2) : ℝ)| < ε := by
  intro T hTU hTs
  have hAcard : Fintype.card ↥(powersetCard (q ^ 2) U) = (q ^ 3).choose (q ^ 2) := by
    rw [Fintype.card_coe, card_powersetCard, hU]
  have hmem : (⟨T.card, T⟩ : Σ _ : ℕ, Finset X) ∈ (range (s + 1)).sigma (fun j => powersetCard j U) := by
    rw [mem_sigma]
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le hTs), mem_powersetCard.mpr ⟨hTU, rfl⟩⟩
  have h := hω ⟨⟨T.card, T⟩, hmem⟩
  have e1 : (∑ i, ind (Ev U (q ^ 2) s ⟨⟨T.card, T⟩, hmem⟩) (ω i)) =
      ((cover (univ : Finset (Fin N)) (fun i => (ω i).1) T : ℕ) : ℝ) := by
    unfold cover ind
    simp only [Ev, mem_filter, mem_univ, true_and]
    rw [← Finset.sum_boole]
  have e2 : ((Ev U (q ^ 2) s ⟨⟨T.card, T⟩, hmem⟩).card : ℝ) =
      (((q ^ 3 - T.card).choose (q ^ 2 - T.card) : ℕ) : ℝ) := by
    have : (Ev U (q ^ 2) s ⟨⟨T.card, T⟩, hmem⟩).card = #{y ∈ powersetCard (q ^ 2) U | T ⊆ y} := by
      simp only [Ev]
      rw [card_filter, card_filter, ← Finset.sum_attach (powersetCard (q ^ 2) U)]
      simp [Finset.univ_eq_attach]
    rw [this, card_supersets U T (q ^ 2) hTU (by omega), hU]
  rw [e1, e2, hAcard] at h
  exact h

theorem sys_nonempty (q : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 1 ≤ q) :
    Nonempty ↥(powersetCard (q ^ 2) U) := by
  have hCpos : 0 < (q ^ 3).choose (q ^ 2) :=
    Nat.choose_pos (Nat.pow_le_pow_right (by omega) (by omega))
  have : (powersetCard (q ^ 2) U).card = (q ^ 3).choose (q ^ 2) := by rw [card_powersetCard, hU]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (this ▸ hCpos)
  exact ⟨⟨y, hy⟩⟩

open scoped Classical in
open MeasureTheory in
/-- The probability that `N` independent uniform `q²`-subsets of `U` fail the certificate is at
most `|I| / (4 N ε²)`, where `I` is the set of sets of at most `s` points. -/
theorem random_system_prob (q s K N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hs1 : 1 ≤ s) (hKq : K ≤ q ^ 2) (hKs : (K : ℝ) ≤ q * s / 8) (hsq : s + 1 ≤ q ^ 2)
    (hN : 0 < N) (hNe : (N : ℝ) < Real.exp q) {ε : ℝ} (hε : 0 < ε)
    (hb : ε * ∑ j ∈ range (s + 1), (K.choose j : ℝ) < 0.85 * Real.exp (-(s : ℝ) / 4))
    [Nonempty ↥(powersetCard (q ^ 2) U)] [MeasurableSpace ↥(powersetCard (q ^ 2) U)]
    [DiscreteMeasurableSpace ↥(powersetCard (q ^ 2) U)] :
    (Measure.pi fun _ : Fin N => unif ↥(powersetCard (q ^ 2) U))
        {ω | ¬ GoodSys q s K U (fun i => (ω i).1)}
      ≤ ENNReal.ofReal
        ((((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) / (4 * N * ε ^ 2)) := by
  have hbad := prob_bad (Ev U (q ^ 2) s) N hN hε
  have hc : Fintype.card ↥((range (s + 1)).sigma (fun j => powersetCard j U)) =
      ((range (s + 1)).sigma (fun j => powersetCard j U)).card := Fintype.card_coe _
  rw [hc] at hbad
  refine le_trans (measure_mono ?_) hbad
  intro ω hω
  by_contra hcon
  apply hω
  have hall : ∀ t, |(∑ i, ind (Ev U (q ^ 2) s t) (ω i)) / N - ((Ev U (q ^ 2) s t).card : ℝ) /
      Fintype.card ↥(powersetCard (q ^ 2) U)| < ε := by
    intro t
    by_contra h
    exact hcon ⟨t, not_lt.mp h⟩
  exact random_core q s K N U hU hq hs hs1 hKq hKs hsq hN hNe hb (fun i => (ω i).1)
    (fun i => (ω i).2) (freq_of_Ev q s N U hU hsq ω hall)

open scoped Classical in
open MeasureTheory in
theorem random_system (q s K N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hs1 : 1 ≤ s) (hKq : K ≤ q ^ 2) (hKs : (K : ℝ) ≤ q * s / 8) (hsq : s + 1 ≤ q ^ 2)
    (hN : 0 < N) (hNe : (N : ℝ) < Real.exp q) {ε : ℝ} (hε : 0 < ε)
    (ha : (((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) < 4 * N * ε ^ 2)
    (hb : ε * ∑ j ∈ range (s + 1), (K.choose j : ℝ) < 0.85 * Real.exp (-(s : ℝ) / 4)) :
    ∃ ys : Fin N → Finset X, (∀ i, ys i ⊆ U ∧ (ys i).card = q ^ 2) ∧
      (∀ Z ⊆ U, Z.card ≤ K → ∃ i, Disjoint Z (ys i)) ∧
      ∃ T ⊆ U, T.card ≤ q ^ 2 ∧ ∀ i, ¬ Disjoint T (ys i) := by
  haveI := sys_nonempty q U hU (by omega)
  letI : MeasurableSpace ↥(powersetCard (q ^ 2) U) := ⊤
  haveI : DiscreteMeasurableSpace ↥(powersetCard (q ^ 2) U) := ⟨fun _ => trivial⟩
  have hcardι : (Fintype.card ↥((range (s + 1)).sigma (fun j => powersetCard j U)) : ℝ) <
      4 * N * ε ^ 2 := by simpa [Fintype.card_coe] using ha
  obtain ⟨ω, hω⟩ := exists_concentrated (Ev U (q ^ 2) s) N hN hε hcardι
  obtain ⟨h1, h2, -⟩ := random_core q s K N U hU hq hs hs1 hKq hKs hsq hN hNe hb (fun i => (ω i).1)
    (fun i => (ω i).2) (freq_of_Ev q s N U hU hsq ω hω)
  exact ⟨fun i => (ω i).1, fun i => mem_powersetCard.mp (ω i).2, h1, h2⟩

theorem sum_choose_le (a s : ℕ) : ∑ j ∈ range (s + 1), a.choose j ≤ (a + 1) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    have h1 : a.choose (s + 1) ≤ a ^ (s + 1) := Nat.choose_le_pow _ _
    have h2 : a ^ (s + 1) ≤ a * (a + 1) ^ s := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) _)
    calc ∑ j ∈ range (s + 1), a.choose j + a.choose (s + 1) ≤ (a + 1) ^ s + a * (a + 1) ^ s :=
          Nat.add_le_add ih (h1.trans h2)
      _ = (a + 1) ^ (s + 1) := by ring

/-- Elementary consequences of the choice of `s`. -/
theorem asymp_basic (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hN : 10000 ≤ N) (hNe : (N : ℝ) < Real.exp q)
    (hNs : (q ^ 3 + 1) ^ (4 * s) ≤ N) :
    q * s / 8 ≤ q ^ 2 ∧ ((q * s / 8 : ℕ) : ℝ) ≤ q * s / 8 ∧ s + 1 ≤ q ^ 2 := by
  have hs1 : 1 ≤ s := hs.pos
  have hq0 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : (0 : ℕ) < N := by omega
  -- 4 s < q
  have h4s : 4 * s < q := by
    have hge : Real.exp (4 * s : ℕ) ≤ (((q ^ 3 + 1) ^ (4 * s) : ℕ) : ℝ) := by
      have he : Real.exp 1 ≤ ((q ^ 3 + 1 : ℕ) : ℝ) := by
        have := Real.exp_one_lt_d9
        have h64 : (64 : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
        push_cast
        linarith
      calc Real.exp ((4 * s : ℕ) : ℝ) = (Real.exp 1) ^ (4 * s) := by
            rw [← Real.exp_nat_mul]; simp
        _ ≤ ((q ^ 3 + 1 : ℕ) : ℝ) ^ (4 * s) := pow_le_pow_left₀ (Real.exp_pos 1).le he _
        _ = _ := by push_cast; ring
    have hNR : (((q ^ 3 + 1) ^ (4 * s) : ℕ) : ℝ) ≤ N := by exact_mod_cast hNs
    have : Real.exp ((4 * s : ℕ) : ℝ) < Real.exp q := lt_of_le_of_lt (hge.trans hNR) hNe
    have := Real.exp_lt_exp.mp this
    exact_mod_cast this
  set K : ℕ := q * s / 8 with hKdef
  have hKs : (K : ℝ) ≤ q * s / 8 := by
    have : ((q * s / 8 : ℕ) : ℝ) ≤ ((q * s : ℕ) : ℝ) / 8 := Nat.cast_div_le
    simpa using this
  have hKq : K ≤ q ^ 2 := by
    have : q * s / 8 ≤ q * s := Nat.div_le_self _ _
    nlinarith
  have hsq : s + 1 ≤ q ^ 2 := by nlinarith
  exact ⟨hKq, hKs, hsq⟩

/-- The choice `ε = ρ^(-16)` with `ρ^48 = N`. -/
theorem asymp_eps (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hN : 10000 ≤ N) (hNe : (N : ℝ) < Real.exp q)
    (hNs : (q ^ 3 + 1) ^ (4 * s) ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧
      (((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) < 4 * N * ε ^ 2 ∧
      (((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) / (4 * N * ε ^ 2) ≤
        1 / (4 * (N : ℝ) ^ ((1 : ℝ) / 12)) ∧
      ε * ∑ j ∈ range (s + 1), ((q * s / 8).choose j : ℝ) < 0.85 * Real.exp (-(s : ℝ) / 4) := by
  have hs1 : 1 ≤ s := hs.pos
  have hq0 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : (0 : ℕ) < N := by omega
  -- 4 s < q
  have h4s : 4 * s < q := by
    have hge : Real.exp (4 * s : ℕ) ≤ (((q ^ 3 + 1) ^ (4 * s) : ℕ) : ℝ) := by
      have he : Real.exp 1 ≤ ((q ^ 3 + 1 : ℕ) : ℝ) := by
        have := Real.exp_one_lt_d9
        have h64 : (64 : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
        push_cast
        linarith
      calc Real.exp ((4 * s : ℕ) : ℝ) = (Real.exp 1) ^ (4 * s) := by
            rw [← Real.exp_nat_mul]; simp
        _ ≤ ((q ^ 3 + 1 : ℕ) : ℝ) ^ (4 * s) := pow_le_pow_left₀ (Real.exp_pos 1).le he _
        _ = _ := by push_cast; ring
    have hNR : (((q ^ 3 + 1) ^ (4 * s) : ℕ) : ℝ) ≤ N := by exact_mod_cast hNs
    have : Real.exp ((4 * s : ℕ) : ℝ) < Real.exp q := lt_of_le_of_lt (hge.trans hNR) hNe
    have := Real.exp_lt_exp.mp this
    exact_mod_cast this
  set K : ℕ := q * s / 8 with hKdef
  have hKs : (K : ℝ) ≤ q * s / 8 := by
    have : ((q * s / 8 : ℕ) : ℝ) ≤ ((q * s : ℕ) : ℝ) / 8 := Nat.cast_div_le
    simpa using this
  have hKq : K ≤ q ^ 2 := by
    have : q * s / 8 ≤ q * s := Nat.div_le_self _ _
    nlinarith
  have hsq : s + 1 ≤ q ^ 2 := by nlinarith
  -- the parameter ρ with ρ^48 = N
  set ρ : ℝ := (N : ℝ) ^ ((1 : ℝ) / 48) with hρ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hNpos _
  have hρ48 : ρ ^ 48 = N := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hρ118 : (1.18 : ℝ) ≤ ρ := by
    by_contra h
    push Not at h
    have h1 : ρ ^ 48 < (1.18 : ℝ) ^ 48 := pow_lt_pow_left₀ h hρpos.le (by norm_num)
    have h2 : (1.18 : ℝ) ^ 48 ≤ 10000 := by norm_num
    have h3 : (10000 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hρ1 : 1 ≤ ρ := by linarith
  set P : ℕ := (q ^ 3 + 1) ^ s with hP
  have hP4 : (P : ℝ) ^ 4 ≤ ρ ^ 48 := by
    rw [hρ48]
    have : P ^ 4 ≤ N := by rw [hP, ← pow_mul, mul_comm]; exact hNs
    exact_mod_cast this
  have hP12 : (P : ℝ) ≤ ρ ^ 12 := by
    have : (P : ℝ) ^ 4 ≤ (ρ ^ 12) ^ 4 := by rw [← pow_mul]; exact hP4
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have hexp : Real.exp ((s : ℝ) / 4) ≤ ρ ^ 3 := by
    have hge : Real.exp ((4 * s : ℕ) : ℝ) ≤ N := by
      have he : Real.exp 1 ≤ ((q ^ 3 + 1 : ℕ) : ℝ) := by
        have := Real.exp_one_lt_d9
        have h64 : (64 : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
        push_cast
        linarith
      calc Real.exp ((4 * s : ℕ) : ℝ) = (Real.exp 1) ^ (4 * s) := by
            rw [← Real.exp_nat_mul]; simp
        _ ≤ ((q ^ 3 + 1 : ℕ) : ℝ) ^ (4 * s) := pow_le_pow_left₀ (Real.exp_pos 1).le he _
        _ = (((q ^ 3 + 1) ^ (4 * s) : ℕ) : ℝ) := by push_cast; ring
        _ ≤ N := by exact_mod_cast hNs
    have : (Real.exp ((s : ℝ) / 4)) ^ 16 ≤ (ρ ^ 3) ^ 16 := by
      have e1 : (Real.exp ((s : ℝ) / 4)) ^ 16 = Real.exp ((4 * s : ℕ) : ℝ) := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have e2 : (ρ ^ 3) ^ 16 = N := by
        rw [← pow_mul]; norm_num; exact hρ48
      rw [e1, e2]; exact hge
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  set ε : ℝ := 1 / ρ ^ 16 with hε
  have hεpos : 0 < ε := by positivity
  -- hypotheses of `random_system`
  have hcardI : (((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) ≤ P := by
    rw [card_sigma]
    have : ∑ j ∈ range (s + 1), (powersetCard j U).card = ∑ j ∈ range (s + 1), (q ^ 3).choose j := by
      refine sum_congr rfl fun j _ => ?_
      rw [card_powersetCard, hU]
    rw [this]
    exact_mod_cast sum_choose_le (q ^ 3) s
  have ha : (((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) < 4 * N * ε ^ 2 := by
    have h16 : (P : ℝ) ≤ ρ ^ 16 := hP12.trans (pow_le_pow_right₀ hρ1 (by norm_num))
    have : 4 * (N : ℝ) * ε ^ 2 = 4 * ρ ^ 16 := by
      rw [← hρ48, hε]; field_simp
    rw [this]
    have : 0 < ρ ^ 16 := by positivity
    linarith
  have hb : ε * ∑ j ∈ range (s + 1), (K.choose j : ℝ) < 0.85 * Real.exp (-(s : ℝ) / 4) := by
    have hsumK : (∑ j ∈ range (s + 1), (K.choose j : ℝ)) ≤ P := by
      have h1 : ∑ j ∈ range (s + 1), K.choose j ≤ (K + 1) ^ s := sum_choose_le K s
      have h2 : (K + 1) ^ s ≤ P := by
        rw [hP]
        apply Nat.pow_le_pow_left
        have : K ≤ q ^ 2 := hKq
        have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact_mod_cast h1.trans h2
    have hnegexp : Real.exp (-(s : ℝ) / 4) = (Real.exp ((s : ℝ) / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hex0 := Real.exp_pos ((s : ℝ) / 4)
    have hlow : (ρ ^ 3)⁻¹ ≤ Real.exp (-(s : ℝ) / 4) := by
      rw [hnegexp]
      exact inv_anti₀ hex0 hexp
    have hε12 : ε * ∑ j ∈ range (s + 1), (K.choose j : ℝ) ≤ ρ ^ 12 / ρ ^ 16 := by
      rw [hε, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hsumK.trans hP12) (by positivity)
    have h4 : ρ ^ 12 / ρ ^ 16 = (ρ ^ 3)⁻¹ * (ρ⁻¹) := by
      field_simp
    have hρinv : ρ⁻¹ < 0.85 := by
      rw [inv_lt_comm₀ hρpos (by norm_num)]
      norm_num
      linarith
    have hpos3 : 0 < (ρ ^ 3)⁻¹ := by positivity
    calc ε * ∑ j ∈ range (s + 1), (K.choose j : ℝ) ≤ (ρ ^ 3)⁻¹ * ρ⁻¹ := h4 ▸ hε12
      _ < (ρ ^ 3)⁻¹ * 0.85 := mul_lt_mul_of_pos_left hρinv hpos3
      _ = 0.85 * (ρ ^ 3)⁻¹ := by ring
      _ ≤ 0.85 * Real.exp (-(s : ℝ) / 4) := by linarith [hlow]
  have hratio : (((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) / (4 * N * ε ^ 2) ≤
      1 / (4 * (N : ℝ) ^ ((1 : ℝ) / 12)) := by
    have hden : 4 * (N : ℝ) * ε ^ 2 = 4 * ρ ^ 16 := by
      rw [← hρ48, hε]; field_simp
    have h12 : (N : ℝ) ^ ((1 : ℝ) / 12) = ρ ^ 4 := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    rw [hden, h12, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc := hcardI.trans hP12
    calc (((range (s + 1)).sigma (fun j => powersetCard j U)).card : ℝ) * (4 * ρ ^ 4)
        ≤ ρ ^ 12 * (4 * ρ ^ 4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 * (4 * ρ ^ 16) := by ring
  exact ⟨ε, hεpos, ha, hratio, hb⟩

/-- The statement of Proposition `randomcert` of the paper for `N` demands, with `s` odd,
`(q³ + 1)^(4 s) ≤ N < e^q`, `10000 ≤ N`, `4 ≤ q` and `K = ⌊q s / 8⌋`. -/
theorem random_system_asymp (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hN : 10000 ≤ N) (hNe : (N : ℝ) < Real.exp q)
    (hNs : (q ^ 3 + 1) ^ (4 * s) ≤ N) :
    ∃ ys : Fin N → Finset X, (∀ i, ys i ⊆ U ∧ (ys i).card = q ^ 2) ∧
      (∀ Z ⊆ U, Z.card ≤ q * s / 8 → ∃ i, Disjoint Z (ys i)) ∧
      ∃ T ⊆ U, T.card ≤ q ^ 2 ∧ ∀ i, ¬ Disjoint T (ys i) := by
  obtain ⟨hKq, hKs, hsq⟩ := asymp_basic q s N U hU hq hs hN hNe hNs
  obtain ⟨ε, hε, ha, _, hb⟩ := asymp_eps q s N U hU hq hs hN hNe hNs
  exact random_system q s (q * s / 8) N U hU hq hs hs.pos hKq hKs hsq (by omega) hNe hε ha hb

open scoped Classical in
open MeasureTheory in
/-- With `N` independent uniform `q²`-subsets of `U`, the probability that the demands fail the
conclusion of `random_system_asymp` is at most `1 / (4 N^(1/12))`, which tends to `0` as `N`
grows. -/
theorem random_system_asymp_prob (q s N : ℕ) (U : Finset X) (hU : U.card = q ^ 3) (hq : 4 ≤ q)
    (hs : Odd s) (hN : 10000 ≤ N) (hNe : (N : ℝ) < Real.exp q)
    (hNs : (q ^ 3 + 1) ^ (4 * s) ≤ N)
    [Nonempty ↥(powersetCard (q ^ 2) U)] [MeasurableSpace ↥(powersetCard (q ^ 2) U)]
    [DiscreteMeasurableSpace ↥(powersetCard (q ^ 2) U)] :
    (Measure.pi fun _ : Fin N => unif ↥(powersetCard (q ^ 2) U))
        {ω | ¬ GoodSys q s (q * s / 8) U (fun i => (ω i).1)}
      ≤ ENNReal.ofReal (1 / (4 * (N : ℝ) ^ ((1 : ℝ) / 12))) := by
  obtain ⟨hKq, hKs, hsq⟩ := asymp_basic q s N U hU hq hs hN hNe hNs
  obtain ⟨ε, hε, _, hratio, hb⟩ := asymp_eps q s N U hU hq hs hN hNe hNs
  exact (random_system_prob q s (q * s / 8) N U hU hq hs hs.pos hKq hKs hsq (by omega) hNe hε hb).trans
    (ENNReal.ofReal_le_ofReal hratio)

end Random

end Mwds
