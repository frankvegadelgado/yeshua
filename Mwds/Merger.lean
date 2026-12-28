module

public import Mathlib

@[expose] public section

/-!
# Cost of a round (Lemma `merger`)

* `matching_le_cover`: a matching has at most as many edges as a vertex cover has vertices, so a
  matching and a cover of equal size are both optimal.
* `merge_card`: merging the pairs of a matching of disjoint pairs removes exactly `|M|` groups.
* `bit_separation`: two distinct labels below `2^m` differ in some bit `k < m`, so if no split
  has an admissible pair across it, no admissible pair exists.
* `Ifam_union`: `I(Q ∪ Q') = I(Q) ∩ I(Q')`.
-/

open Finset

namespace Mwds

section Duality

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Weak duality for bipartite graphs. -/
theorem matching_le_cover (E : α → β → Prop) (M : Finset (α × β)) (hM : ∀ p ∈ M, E p.1 p.2)
    (hinj1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) (hinj2 : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)
    (C₁ : Finset α) (C₂ : Finset β) (hC : ∀ a b, E a b → a ∈ C₁ ∨ b ∈ C₂) :
    M.card ≤ C₁.card + C₂.card := by
  classical
  let g : α × β → α ⊕ β := fun p => if p.1 ∈ C₁ then Sum.inl p.1 else Sum.inr p.2
  have hmaps : ∀ p ∈ M, g p ∈ C₁.disjSum C₂ := by
    intro p hp
    simp only [g]
    split_ifs with h
    · exact Finset.inl_mem_disjSum.mpr h
    · rcases hC _ _ (hM p hp) with h' | h'
      · exact absurd h' h
      · exact Finset.inr_mem_disjSum.mpr h'
  have hinj : Set.InjOn g (M : Set (α × β)) := by
    intro p hp q hq hpq
    simp only [g] at hpq
    by_cases h1 : p.1 ∈ C₁ <;> by_cases h2 : q.1 ∈ C₁ <;> simp only [h1, h2, if_true, if_false] at hpq
    · exact hinj1 p hp q hq (Sum.inl.inj hpq)
    · exact absurd hpq (by simp)
    · exact absurd hpq (by simp)
    · exact hinj2 p hp q hq (Sum.inr.inj hpq)
  have := card_le_card_of_injOn g hmaps hinj
  simpa using this

end Duality

section Merge

variable {α : Type*} [DecidableEq α]

/-- Merging the pairs `(a, b)` of `M` sends `b` to `a`. -/
noncomputable def mergeMap (M : Finset (α × α)) (x : α) : α :=
  if h : ∃ p ∈ M, p.2 = x then h.choose.1 else x

/-- Merging the pairs of a family of pairwise disjoint pairs removes exactly `|M|` groups. -/
theorem merge_card (H : Finset α) (M : Finset (α × α)) (hH : ∀ p ∈ M, p.1 ∈ H ∧ p.2 ∈ H)
    (hne : ∀ p ∈ M, p.1 ≠ p.2)
    (hdisj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    (H.image (mergeMap M)).card + M.card = H.card := by
  classical
  have hinj : Set.InjOn Prod.snd (M : Set (α × α)) := by
    intro p hp q hq h
    by_contra hpq
    exact (hdisj p hp q hq hpq).2.2.2 h
  have himg : H.image (mergeMap M) = H \ M.image Prod.snd := by
    ext y
    simp only [mem_image, mem_sdiff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      unfold mergeMap
      split_ifs with h
      · obtain ⟨hp, hp2⟩ := h.choose_spec
        refine ⟨(hH _ hp).1, ?_⟩
        rintro ⟨q, hq, hqy⟩
        by_cases hpq : h.choose = q
        · rw [← hpq] at hqy
          exact hne _ hp hqy.symm
        · exact (hdisj _ hp q hq hpq).2.1 hqy.symm
      · refine ⟨hx, ?_⟩
        rintro ⟨q, hq, hqy⟩
        exact h ⟨q, hq, hqy⟩
    · rintro ⟨hy, hn⟩
      refine ⟨y, hy, ?_⟩
      unfold mergeMap
      rw [dif_neg]
      rintro ⟨q, hq, hqy⟩
      exact hn ⟨q, hq, hqy⟩
  rw [himg, card_sdiff_of_subset]
  · rw [card_image_of_injOn hinj]
    have : M.card ≤ H.card := by
      rw [← card_image_of_injOn hinj]
      exact card_le_card (fun y hy => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
        exact (hH q hq).2)
    omega
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    exact (hH q hq).2

end Merge

/-- Two distinct labels below `2^m` differ in some bit `k < m`. -/
theorem bit_separation (m a b : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) (hab : a ≠ b) :
    ∃ k < m, a.testBit k ≠ b.testBit k := by
  by_contra hcon
  push Not at hcon
  apply hab
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · exact hcon k hk
  · push Not at hk
    have h1 : a < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hk)
    have h2 : b < 2 ^ k := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hk)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- If no bit split has an admissible pair across it, no admissible pair exists. -/
theorem no_admissible_pair (m : ℕ) (adm : ℕ → ℕ → Prop) (hsym : ∀ a b, adm a b → adm b a)
    (hno : ∀ k < m, ∀ a b, a.testBit k = false → b.testBit k = true → ¬ adm a b) :
    ∀ a b, a < 2 ^ m → b < 2 ^ m → a ≠ b → ¬ adm a b := by
  intro a b ha hb hab hadm
  obtain ⟨k, hk, hne⟩ := bit_separation m a b ha hb hab
  cases h1 : a.testBit k <;> cases h2 : b.testBit k
  · exact hne (by rw [h1, h2])
  · exact hno k hk a b h1 h2 hadm
  · exact hno k hk b a h2 h1 (hsym _ _ hadm)
  · exact hne (by rw [h1, h2])

section Inter

variable {V U : Type*} [DecidableEq V] [Fintype V]

/-- `I(Q)`: the candidates in `A u` for every `u ∈ Q`. -/
def Ifam (A : U → Finset V) (Q : Finset U) : Finset V := Finset.univ.filter fun a => ∀ u ∈ Q, a ∈ A u

theorem Ifam_union [DecidableEq U] (A : U → Finset V) (Q Q' : Finset U) :
    Ifam A (Q ∪ Q') = Ifam A Q ∩ Ifam A Q' := by
  ext a
  simp only [Ifam, mem_filter, mem_univ, true_and, mem_inter, mem_union]
  constructor
  · intro h; exact ⟨fun u hu => h u (Or.inl hu), fun u hu => h u (Or.inr hu)⟩
  · rintro ⟨h1, h2⟩ u (hu | hu)
    · exact h1 u hu
    · exact h2 u hu

end Inter

end Mwds
