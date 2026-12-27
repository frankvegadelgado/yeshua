module

public import Mwds.Domination
public import Mwds.Expansion
public import Mwds.Binary

@[expose] public section

/-!
# The transfer on the expansion

Let `A` be a graph on `V` with a proper edge coloring `col` by `d > 0` colors and `bexp A col` its
expansion. `main` collects the facts proved about the expansion and the transfer:

1. the expansion is symmetric, loopless and bipartite;
2. every dominating set has at least `2 n d` vertices, and some dominating set has exactly `2 n d`;
3. every dominating set of the expansion has a vertex owned by each vertex of `A`;
4. if `A` has maximum degree at most `Δ`, the projection of a dominating set `D` of the expansion
   has `n` vertices, at most `(Δ + 1)` times the size of any dominating set of `A`;
5. let `A0` be a dominating set of `A` and `b` an integer with `1 ≤ b ≤ γ(A)`. There are binary
   weights `w` on the expansion, a lift `L` with loss `1` and a decoder `P` with loss `|A0| / b`
   such that the minimum weight of a dominating set of the expansion is `b`, `w(L(S)) = |S|` and
   `P(L(S)) = S` for every dominating set `S` of `A`, and a dominating set `D` of the expansion of
   weight at most `ρ` times the weight of every dominating set gives the dominating set `P(D)` of
   `A` with at most `(|A0| / b) * ρ` times the size of every dominating set of `A`.

Remark (known hardness). Minimum dominating set is hard to approximate on bipartite graphs: it is NP-hard to approximate within `1 + 1/390` on bipartite graphs of maximum degree at most `3` (Chlebík and Chlebíková, Information and Computation 206 (2008), Theorem 6); there are absolute constants `C > 0` and `B₀ ≥ 3` such that for every `B ≥ B₀` it is NP-hard to approximate within `ln B - C ln ln B` on bipartite graphs of maximum degree at most `B` (the same paper, Theorem 3, from the result of Trevisan on Set Cover with sets of size at most `B`); and Set Cover is NP-hard to approximate within `(1 - ε) ln n` (Dinur and Steurer, STOC 2014), which gives the same bound for dominating set in bipartite graphs through the reduction of Theorem 1 of the same paper. Transfer and P = NP: a polynomial-time transfer from the expansion to the graph with loss bounded independently of d exists if and only if P = NP (Theorem thm:equivalence of the paper). If P = NP, an optimum dominating set A of the graph is computable in polynomial time, and b = |A| gives binary weights with lift loss 1 and decoder loss 1 (item 5). Conversely, such a transfer together with rho d < 4/3 would approximate dominating set on bipartite graphs of maximum degree d within a factor independent of d, which gives P = NP by the hardness above. This equivalence and the cited hardness results are not formalized.
-/

open scoped Classical

namespace Mwds

section Projection

variable {V : Type*} [Fintype V] {d : ℕ} {A : V → V → Prop} {col : V → V → Fin d}

/-- The projection of a dominating set of the expansion on `A` is the set of all vertices. -/
theorem proj_univ (hd : 0 < d) {D : Finset (Vtx V d)} (hD : IsDom (bexp A col) D) :
    D.image Vtx.own = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro u
  obtain ⟨y, hy, hu⟩ := owners_univ hd hD u
  exact Finset.mem_image.mpr ⟨y, hy, hu⟩

/-- The projection of a dominating set of the expansion has at most `Δ + 1` times the size of any
dominating set of `A`, when every vertex of `A` has at most `Δ` neighbors. -/
theorem proj_ratio (hd : 0 < d) {Δ : ℕ} (hΔ : ∀ y, (Finset.univ.filter (A y)).card ≤ Δ)
    {D : Finset (Vtx V d)} (hD : IsDom (bexp A col) D) {S : Finset V} (hS : IsDom A S) :
    (D.image Vtx.own).card ≤ (Δ + 1) * S.card := by
  rw [proj_univ hd hD, Finset.card_univ]
  exact card_le_of_dom hΔ hS

end Projection

/-- The factor of the weighted algorithm on the expansion for `d ≥ 2`. -/
noncomputable def rho (d : ℕ) : ℝ := 4 * ((d : ℝ) - 1) / (3 * (d : ℝ) - 2)

theorem rho_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ rho d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold rho
  apply div_nonneg <;> linarith

theorem rho_lt {d : ℕ} (hd : 2 ≤ d) : rho d < 4 / 3 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold rho
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem rho_two : rho 2 = 1 := by unfold rho; norm_num

theorem rho_three : rho 3 = 8 / 7 := by unfold rho; norm_num

theorem rho_four : rho 4 = 6 / 5 := by unfold rho; norm_num

/-- The main theorem: structure of the expansion, binary weights, lift and decoder, and the
transfer. -/
theorem main {V : Type*} [Fintype V] {d : ℕ} {A : V → V → Prop} {col : V → V → Fin d}
    (hd : 0 < d) (h : EdgeColored A col) :
    ((∀ x y, bexp A col x y → bexp A col y x) ∧ (∀ x, ¬ bexp A col x x) ∧
      (∀ x y, bexp A col x y → x.side ≠ y.side)) ∧
    ((∀ D, IsDom (bexp A col) D → 2 * (Fintype.card V * d) ≤ D.card) ∧
      ∃ D, IsDom (bexp A col) D ∧ D.card = 2 * (Fintype.card V * d)) ∧
    (∀ D, IsDom (bexp A col) D → ∀ u, ∃ y ∈ D, y.own = u) ∧
    (∀ Δ : ℕ, (∀ y, (Finset.univ.filter (A y)).card ≤ Δ) →
      ∀ D, IsDom (bexp A col) D → ∀ S, IsDom A S →
        (D.image Vtx.own).card ≤ (Δ + 1) * S.card) ∧
    (∀ A0 : Finset V, IsDom A A0 → ∀ b : ℕ, 1 ≤ b → (∀ S, IsDom A S → b ≤ S.card) →
      ∃ w : Vtx V d → ℝ, (∀ x, w x = 0 ∨ w x = 1) ∧
        (∃ Z, IsDom (bexp A col) Z ∧ wt w Z = b) ∧
        (∀ D, IsDom (bexp A col) D → (b : ℝ) ≤ wt w D) ∧
        ∃ (L : Lift A (bexp A col) w 1) (P : Decoder A (bexp A col) w ((A0.card : ℝ) / b)),
          (∀ S, IsDom A S → wt w (L.toFun S) = S.card ∧ P.toFun (L.toFun S) = S) ∧
          ∀ ρ : ℝ, 0 ≤ ρ → ∀ D, IsDom (bexp A col) D →
            (∀ D', IsDom (bexp A col) D' → wt w D ≤ ρ * wt w D') →
            IsDom A (P.toFun D) ∧
              ∀ S, IsDom A S → ((P.toFun D).card : ℝ) ≤ (A0.card : ℝ) / b * ρ * S.card) := by
  refine ⟨⟨fun _ _ hxy => bexp_symm h hxy, fun x => bexp_irrefl h x,
      fun _ _ hxy => bexp_side hxy⟩,
    gamma_expansion h, fun _ hD u => owners_univ hd hD u,
    fun _ hΔ _ hD _ hS => proj_ratio hd hΔ hD hS, ?_⟩
  intro A0 hA0 b hb1 hb
  obtain ⟨w, L, P, hbin, hZ, hge, hLP⟩ := binary (col := col) hd hA0 hb1 hb
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  refine ⟨w, hbin, hZ, hge, L, P, hLP, ?_⟩
  intro ρ hρ D hD happ
  have h := transfer L P (by positivity) hρ hD happ
  refine ⟨h.1, fun S hS => ?_⟩
  have := h.2 S hS
  simpa [one_mul] using this

end Mwds
