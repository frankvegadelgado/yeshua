module

public import Mathlib

@[expose] public section

/-!
# Concentration of random incidence systems

Draw `n` points independently and uniformly from a finite type `S`. For a finset `E` of `S` the
frequency of `E` among the draws is within `ε` of `|E| / |S|`, except with probability at most
`1 / (4 n ε²)` (`cheb_pi`, Chebyshev's inequality for the sum of `n` independent indicators). If
there are fewer than `4 n ε²` events `E t`, all frequencies are within `ε` simultaneously for some
draw (`exists_concentrated`, the union bound). In the paper the draws are the random `r`-subsets,
the events are the sets of subsets containing a fixed set `T` of points, and the frequency is `p_T`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace Mwds

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- The uniform measure on a finite type. -/
noncomputable def unif (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S] : Measure S :=
  (PMF.uniformOfFintype S).toMeasure

instance : IsProbabilityMeasure (unif S) := by unfold unif; infer_instance

theorem unif_finset (E : Finset S) : unif S (E : Set S) = (E.card : ENNReal) / (Fintype.card S) := by
  unfold unif
  rw [PMF.toMeasure_apply_finset]
  simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]

theorem real_unif_finset (E : Finset S) : (unif S).real (E : Set S) = (E.card : ℝ) / Fintype.card S := by
  unfold Measure.real
  rw [unif_finset]
  rw [ENNReal.toReal_div]
  simp

noncomputable def ind (E : Finset S) : S → ℝ := fun s => if s ∈ E then 1 else 0

theorem ind_meas (E : Finset S) : Measurable (ind E) := measurable_of_countable _

theorem integral_ind (E : Finset S) : ∫ s, ind E s ∂(unif S) = (E.card : ℝ) / Fintype.card S := by
  have : ind E = Set.indicator (E : Set S) (1 : S → ℝ) := by
    ext s; simp [ind, Set.indicator]
  rw [this, integral_indicator_one (E.measurableSet), real_unif_finset]

theorem ind_mem_Icc (E : Finset S) (s : S) : ind E s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ind; split_ifs <;> simp

theorem cheb_pi (E : Finset S) (n : ℕ) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => unif S) {ω | ε ≤ |(∑ i, ind E (ω i)) / n - (E.card : ℝ) / Fintype.card S|}
      ≤ ENNReal.ofReal (1 / (4 * n * ε ^ 2)) := by
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => unif S with hμ
  have hmem : MemLp (ind E) 2 (unif S) :=
    MemLp.of_bound (ind_meas E).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by
        have := ind_mem_Icc E s
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  have hvar : Var[∑ i : Fin n, fun ω : Fin n → S => ind E (ω i); μ] = ∑ _i : Fin n, Var[ind E; unif S] :=
    variance_sum_pi (μ := fun _ => unif S) (X := fun _ => ind E) (fun _ => hmem)
  have hv1 : Var[ind E; unif S] ≤ 1 / 4 := by
    have := variance_le_sq_of_bounded (μ := unif S) (X := ind E) (a := 0) (b := 1)
      (Filter.Eventually.of_forall (ind_mem_Icc E)) (ind_meas E).aemeasurable
    norm_num at this
    linarith
  have hmemZ : MemLp (∑ i : Fin n, fun ω : Fin n → S => ind E (ω i)) 2 μ := by
    refine memLp_finsetSum' _ fun i _ => ?_
    exact hmem.comp_measurePreserving (measurePreserving_eval _ i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Z : (Fin n → S) → ℝ := fun ω => ∑ i, ind E (ω i) with hZ
  have hZsum : (∑ i : Fin n, fun ω : Fin n → S => ind E (ω i)) = Z := by
    ext ω; simp [hZ, Finset.sum_apply]
  rw [hZsum] at hvar hmemZ
  have hEZ : ∫ ω, Z ω ∂μ = n * ((E.card : ℝ) / Fintype.card S) := by
    rw [hZ, integral_finset_sum]
    · have : ∀ i : Fin n, ∫ ω, ind E (ω i) ∂μ = (E.card : ℝ) / Fintype.card S := by
        intro i
        rw [hμ, integral_comp_eval (μ := fun _ : Fin n => unif S) (ind_meas E).aestronglyMeasurable,
          integral_ind]
      simp [this]
    · intro i _
      exact (hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => unif S) i)).integrable
        (by norm_num)
  have hVZ : Var[Z; μ] ≤ n / 4 := by
    rw [hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) * Var[ind E; unif S] ≤ n * (1 / 4) := mul_le_mul_of_nonneg_left hv1 hn'.le
    linarith
  have hset : {ω | ε ≤ |(∑ i, ind E (ω i)) / n - (E.card : ℝ) / Fintype.card S|} =
      {ω | (n : ℝ) * ε ≤ |Z ω - ∫ ω, Z ω ∂μ|} := by
    ext ω
    simp only [Set.mem_setOf_eq, hEZ]
    have : Z ω - n * ((E.card : ℝ) / Fintype.card S) =
        n * ((∑ i, ind E (ω i)) / n - (E.card : ℝ) / Fintype.card S) := by
      rw [hZ]; field_simp
    rw [this, abs_mul, abs_of_pos hn']
    constructor
    · intro h; exact mul_le_mul_of_nonneg_left h hn'.le
    · intro h; exact le_of_mul_le_mul_left h hn'
  rw [hset]
  refine (meas_ge_le_variance_div_sq hmemZ (mul_pos hn' hε)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ε, hn', hVZ, sq_nonneg (n : ℝ)]

/-- If there are fewer than `4 n ε²` events, some `n` draws have all empirical frequencies within `ε`
of the probabilities. -/
theorem exists_concentrated {ι : Type*} [Fintype ι] (E : ι → Finset S) (n : ℕ) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (hι : (Fintype.card ι : ℝ) < 4 * n * ε ^ 2) :
    ∃ ω : Fin n → S, ∀ t : ι,
      |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S| < ε := by
  by_contra hcon
  push Not at hcon
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => unif S with hμ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcover : (Set.univ : Set (Fin n → S)) ⊆ ⋃ t : ι,
      {ω | ε ≤ |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S|} := by
    intro ω _
    obtain ⟨t, ht⟩ := hcon ω
    exact Set.mem_iUnion.mpr ⟨t, ht⟩
  have h1 : (1 : ENNReal) ≤ ∑ t : ι, ENNReal.ofReal (1 / (4 * n * ε ^ 2)) := by
    calc (1 : ENNReal) = μ Set.univ := (measure_univ).symm
      _ ≤ μ (⋃ t : ι, {ω | ε ≤ |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S|}) :=
          measure_mono hcover
      _ ≤ ∑ t : ι, μ {ω | ε ≤ |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S|} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ t : ι, ENNReal.ofReal (1 / (4 * n * ε ^ 2)) :=
          sum_le_sum fun t _ => cheb_pi (E t) n hn hε
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  have hpos : (0 : ℝ) < 4 * n * ε ^ 2 := by positivity
  have h2 : ((Fintype.card ι : ℕ) : ENNReal) * ENNReal.ofReal (1 / (4 * n * ε ^ 2)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (1 / (4 * n * ε ^ 2))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  rw [h2] at h1
  have h3 : (Fintype.card ι : ℝ) * (1 / (4 * n * ε ^ 2)) < 1 := by
    rw [mul_one_div, div_lt_one hpos]; exact hι
  have h4 : ENNReal.ofReal ((Fintype.card ι : ℝ) * (1 / (4 * n * ε ^ 2))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr h3
  exact absurd h1 (not_le.mpr h4)

/-- The probability that some frequency is off by `ε` or more is at most `card ι / (4 n ε²)`. -/
theorem prob_bad {ι : Type*} [Fintype ι] (E : ι → Finset S) (n : ℕ) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => unif S)
        {ω | ∃ t : ι, ε ≤ |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S|}
      ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) / (4 * n * ε ^ 2)) := by
  set μ : Measure (Fin n → S) := Measure.pi fun _ : Fin n => unif S with hμ
  have hset : {ω : Fin n → S | ∃ t : ι,
      ε ≤ |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S|} =
      ⋃ t : ι, {ω | ε ≤ |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S|} := by
    ext ω; simp
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ t : ι, μ {ω | ε ≤ |(∑ i, ind (E t) (ω i)) / n - ((E t).card : ℝ) / Fintype.card S|}
      ≤ ∑ t : ι, ENNReal.ofReal (1 / (4 * n * ε ^ 2)) :=
        sum_le_sum fun t _ => cheb_pi (E t) n hn hε
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) / (4 * n * ε ^ 2)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        have h1 : ((Fintype.card ι : ℕ) : ENNReal) = ENNReal.ofReal (Fintype.card ι) :=
          (ENNReal.ofReal_natCast _).symm
        rw [h1, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

end Mwds
