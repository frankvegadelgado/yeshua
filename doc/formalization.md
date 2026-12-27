# Expansion - formalization notes

## Main result

`Mwds.main`: for a graph `A` on `V` with a proper symmetric edge colouring `col` by `d > 0` colours (`EdgeColored A col`), the expansion `bexp A col` on the vertices `Vtx V d` satisfies the following.

1. `bexp A col` is symmetric, loopless and bipartite (`bexp_symm`, `bexp_irrefl`, `bexp_side`).
2. Every dominating set has at least `2 n d` vertices and some dominating set has exactly `2 n d` (`card_ge`, `exists_dom`, `gamma_expansion`).
3. Every dominating set has a vertex owned by every vertex of `V` (`owners_univ`).
4. If every vertex of `A` has at most `Δ` neighbours, a dominating set `D` of the expansion and a dominating set `S` of `A` satisfy `|π(D)| ≤ (Δ + 1)|S|` (`proj_ratio`, from `card_le_of_dom`).
5. Binary weights, lift and decoder (`binary`) and transfer (`transfer`): for a dominating set `A0` of `A` and `b` with `1 ≤ b ≤ |S|` for every dominating set `S` of `A`, there are weights `w` with values in `{0, 1}`, a dominating set `Z` of the expansion with `wt w Z = b` such that every dominating set has weight at least `b` (`zset_dom`, `zset_wt`, `dom_weight`), a lift `L` with loss `1` and a decoder `P` with loss `|A0| / b` such that `wt w (L S) = |S|` and `P (L S) = S` for every dominating set `S` of `A` (`liftset_wt`, `tset_lift`). If `ρ ≥ 0` and `D` dominates the expansion with `wt w D ≤ ρ wt w D'` for every dominating set `D'` of the expansion, then `P D` dominates `A` and `|P D| ≤ (|A0| / b) ρ |S|` for every dominating set `S` of `A`.

## Proof

`IsDom R D` says that every vertex is in `D` or is related to a vertex of `D`. A vertex of the expansion is `⟨own, col, side, idx⟩`. The vertices of index `3` are adjacent only inside their block (`nbr_of_top`), so every block meets every dominating set (`block_dom`, `owners_univ`). A block with one vertex of `D` has this vertex of index `3` (`blk_one`). An unpaired block has at least two (`unpaired_two`), and if a block has one, its partner has at least three (`paired_three`). `four_le` gives four for a block and its partner, and `card_ge` sums over the blocks with the partner involution `sig` (`sig_sig`). The vertices of index `3` give the dominating set of size `2 n d` (`exists_dom`).

## Not formalized

Running times are not modelled. `rho_lt` proves `rho d < 4/3` for `d ≥ 2`, where `rho d = 4 (d - 1) / (3 d - 2)`, and `rho_two`, `rho_three`, `rho_four` give `1`, `8/7`, `6/5`. The proofs of the algorithmic theorems of the paper (Theorems `thm:main` and `thm:clock`), Theorem `thm:equivalence` (a degree-independent polynomial-time transfer exists if and only if P = NP) and the results cited in the remark below are not formalized.

## Remark (known hardness)

Minimum dominating set is hard to approximate on bipartite graphs. It is NP-hard to approximate within `1 + 1/390` on bipartite graphs of maximum degree at most `3` (Chlebík and Chlebíková, *Information and Computation* 206 (2008), Theorem 6). There are absolute constants `C > 0` and `B₀ ≥ 3` such that for every `B ≥ B₀` it is NP-hard to approximate within `ln B - C ln ln B` on bipartite graphs of maximum degree at most `B` (the same paper, Theorem 3, from the result of Trevisan on Set Cover with sets of size at most `B`). Set Cover is NP-hard to approximate within `(1 - ε) ln n` (Dinur and Steurer, STOC 2014), which gives the same bound for dominating set in bipartite graphs through the reduction of Theorem 1 of the same paper. Transfer and P = NP: a polynomial-time transfer from the expansion to the graph with loss bounded independently of d exists if and only if P = NP (Theorem `thm:equivalence` of the paper). If P = NP, an optimum dominating set A of the graph is computable in polynomial time, and b = |A| gives binary weights with lift loss 1 and decoder loss 1 (item 5). Conversely, such a transfer together with rho d < 4/3 would approximate dominating set on bipartite graphs of maximum degree d within a factor independent of d, which gives P = NP by the hardness above. This equivalence and the cited hardness results are not formalized.

