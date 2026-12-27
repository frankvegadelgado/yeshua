# Domination in a Bipartite Expansion of Maximum Degree Four and P = NP

Repository: yeshua, https://github.com/frankvegadelgado/yeshua

Prove2.me theorem `Mwds.main`: https://prove2.me/theorems/f402e156-77ab-572e-9e38-de5c2e721286

Lean 4 formalization and manuscript (`doc/paper.tex`). A proper edge colouring of a bipartite graph `G` of maximum degree `d` with `d` colours defines the expansion `B_χ(G)`: one block of eight vertices for every vertex and colour, with `8nd` vertices, maximum degree `4` and the edges between blocks forming a matching. The paper gives a `4(d-1)/(3d-2)`-approximation for the weighted domination problem on the expansion (`d ≥ 2`), a factor `12035/6006` for graphs of maximum degree at most `4`, the transfer to the unweighted graph `G` from a lift and a decoder with losses `c_L` and `c_P`, explicit binary weights with a lift and a decoder, and the equivalence of a degree-independent polynomial-time transfer with P = NP.

Lean proves the structure of the expansion, `γ(B) = 2nd`, that the projection of a dominating set is `V(G)`, the bound `n ≤ (Δ+1)|S|`, and the transfer: a lift with loss `c_L`, a decoder with loss `c_P` and a dominating set of the expansion with factor `ρ` give a dominating set of `G` with factor `c_L c_P ρ`. It also constructs binary weights `w`, a lift `L` with `w(L(S)) = |S|` and a decoder `P` with `P(L(S)) = S` and loss `|A|/b` from a dominating set `A` of `G` and an integer `b ≤ γ(G)` (`Mwds.binary`, `Mwds.main`). The algorithmic theorems, the equivalence with P = NP and the cited hardness results are not formalized.

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves. |
| `formalization.yaml` | Machine-readable inventory. |
| `Mwds/Domination.lean` | Domination (`IsDom`, `wt`), `card_le_of_dom`, lifts and decoders (`Lift`, `Decoder`) and `transfer`. |
| `Mwds/Expansion.lean` | The expansion `bexp`: `EdgeColored`, `bexp_symm`, `bexp_irrefl`, `bexp_side`, the blocks (`block_dom`, `unpaired_two`, `paired_three`, `four_le`), `card_ge`, `exists_dom`, `gamma_expansion`, `owners_univ`. |
| `Mwds/Binary.lean` | The binary weights `bw`, the lift `liftset`, the decoder `pdec`, `zset_dom`, `zset_wt`, `dom_weight`, `liftset_wt`, `tset_lift` and `binary`. |
| `Mwds/Main.lean` | `proj_univ`, `proj_ratio`, `rho` with `rho_lt`, `rho_two`, `rho_three`, `rho_four` and the main theorem `main`. |
| `scripts/` | Axiom check and the declaration-graph extraction. |
| `prove2me/` | Generation and upload scripts and the platform tree of `Mwds.main` (`platform_main`). The workflow `.github/workflows/thm-main.yml` builds and regenerates it on every push. |

## Remark (known hardness)

Minimum dominating set is hard to approximate on bipartite graphs. It is NP-hard to approximate within `1 + 1/390` on bipartite graphs of maximum degree at most `3` (Chlebík and Chlebíková, *Information and Computation* 206 (2008), Theorem 6). There are absolute constants `C > 0` and `B₀ ≥ 3` such that for every `B ≥ B₀` it is NP-hard to approximate within `ln B - C ln ln B` on bipartite graphs of maximum degree at most `B` (the same paper, Theorem 3, from the result of Trevisan on Set Cover with sets of size at most `B`). Set Cover is NP-hard to approximate within `(1 - ε) ln n` (Dinur and Steurer, STOC 2014), which gives the same bound for dominating set in bipartite graphs through the reduction of Theorem 1 of the same paper. Transfer and P = NP: a polynomial-time transfer from the expansion to the graph with loss bounded independently of d exists if and only if P = NP (Theorem `thm:equivalence` of the paper). If P = NP, an optimum dominating set A of the graph is computable in polynomial time, and b = |A| gives binary weights with lift loss 1 and decoder loss 1 (item 5). Conversely, such a transfer together with rho d < 4/3 would approximate dominating set on bipartite graphs of maximum degree d within a factor independent of d, which gives P = NP by the hardness above. This equivalence and the cited hardness results are not formalized.

## Compiling the paper

From the `doc` folder: `pdflatex paper`, `bibtex paper`, `pdflatex paper`, `pdflatex paper`.

## License

Apache-2.0 (`LICENSE`).
