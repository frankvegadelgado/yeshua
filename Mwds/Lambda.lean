module

public import Mwds.Bonferroni

@[expose] public section

/-!
# The inclusion-exclusion price `λ_C`

For `N` demands `ys` and a set `U` of points, `p_T` is the fraction of demands containing `T`
and `a_j` is the minimum of `p_T` over the `j`-subsets of `U` for even `j`, and the maximum for
odd `j` (Lemma `bonf` of the paper). `bonfOK U ys s K` is the test `∑ (-1)^j C(K,j) a_j > 0`.
`lamBonf` is the largest bound `K + 1 + p_Y` over the odd `s` and the `K` that pass the test with
`(|U| + 1)^s ≤ |C|`; it is one of the three terms of `λ_C`.
-/

open Finset
open scoped Classical

namespace Mwds

variable {X : Type*} [DecidableEq X]

/-- The fraction of demands that contain `T`. -/
noncomputable def pT {N : ℕ} (ys : Fin N → Finset X) (T : Finset X) : ℝ :=
  (cover (univ : Finset (Fin N)) ys T : ℝ) / N

/-- The minimum (even `j`) or maximum (odd `j`) of `p_T` over the `j`-subsets of `U`. -/
noncomputable def aj {N : ℕ} (U : Finset X) (ys : Fin N → Finset X) (j : ℕ) : ℝ :=
  if h : (powersetCard j U).Nonempty then
    (if Even j then (powersetCard j U).inf' h (pT ys) else (powersetCard j U).sup' h (pT ys))
  else 0

/-- The test of Lemma `bonf`. -/
def bonfOK {N : ℕ} (U : Finset X) (ys : Fin N → Finset X) (s K : ℕ) : Prop :=
  0 < ∑ j ∈ range (s + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * aj U ys j

/-- The bound of Lemma `bonf` over all odd `s ≤ S` and `K ≤ |U|` that pass the test with
`(|U| + 1)^s ≤ cardC`. -/
noncomputable def lamBonf {N : ℕ} (U : Finset X) (ys : Fin N → Finset X) (pY S cardC : ℕ) : ℕ :=
  ((range (S + 1) ×ˢ range (U.card + 1)).sup fun p =>
    if Odd p.1 ∧ (U.card + 1) ^ p.1 ≤ cardC ∧ bonfOK U ys p.1 p.2 then p.2 + 1 + pY else 0)

theorem lamBonf_ge {N : ℕ} (U : Finset X) (ys : Fin N → Finset X) (pY S cardC s K : ℕ)
    (hs : Odd s) (hsS : s ≤ S) (hK : K ≤ U.card) (hc : (U.card + 1) ^ s ≤ cardC)
    (hok : bonfOK U ys s K) : K + 1 + pY ≤ lamBonf U ys pY S cardC := by
  unfold lamBonf
  have hmem : (s, K) ∈ range (S + 1) ×ˢ range (U.card + 1) :=
    mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have := Finset.le_sup (f := fun p : ℕ × ℕ =>
    if Odd p.1 ∧ (U.card + 1) ^ p.1 ≤ cardC ∧ bonfOK U ys p.1 p.2 then p.2 + 1 + pY else 0) hmem
  simpa [hs, hc, hok] using this

/-- `b = min_e max (⌈L_e⌉, λ) ≥ λ`. -/
theorem price_ge_lam {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (L : ι → ℕ) (lam : ℕ) :
    lam ≤ s.inf' hs fun e => max (L e) lam :=
  Finset.le_inf' _ _ fun e _ => le_max_right _ _

/-- The three properties of a system `ys` of demands that the paper uses. -/
def GoodSys {N : ℕ} (q s K : ℕ) (U : Finset X) (ys : Fin N → Finset X) : Prop :=
  (∀ Z ⊆ U, Z.card ≤ K → ∃ i, Disjoint Z (ys i)) ∧
    (∃ T ⊆ U, T.card ≤ q ^ 2 ∧ ∀ i, ¬ Disjoint T (ys i)) ∧ bonfOK U ys s K

end Mwds
