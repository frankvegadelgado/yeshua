# A Conditional Route to P = NP via Independent Domination - formalization notes

## Main result

`Mids.occ_exists_ids` and the occurrence graph: let `A` be a symmetric loopless graph on `V` with a proper symmetric edge colouring `col` by `k + 3` colours (`EdgeColored A col`) and let `occ A col` be its occurrence graph on `V × Fin (k + 3)`.

1. `occ A col` is symmetric, loopless and bipartite when `A` is, every vertex has at most four neighbours, and exactly four when every vertex of `A` has an edge of each colour (`occ_symm`, `occ_irrefl`, `occ_bipartite`, `occ_deg_le`, `occ_deg_eq`, `occ_bounded_bipartite`).
2. An independent set has at most `Δ |S|` vertices for every dominating set `S` of a graph of maximum degree `Δ` (`ind_card_le`, `ids_card_le`). For the occurrence graph this gives ratio `4` (`occ_ratio_four`), and an independent dominating set exists (`exists_ids_extending`, `occ_exists_ids`).
3. The algorithm: a maximal independent set `M` of the occurrence graph, then `decode A (count M)`, which is an independent dominating set of `A` (`decode_ids`).

## Main theorem

`Mids.pnp`: let `2/5 < δ < 1` and `3 ≤ Δ₀`. Assume `IDSHardness` (for `Δ ≥ Δ₀` and `r < δ Δ`, `IDSApprox Δ r` gives `PEqNP`; Theorem `thm:hard` with `2/5 < δ < 1` as an additional hypothesis) and `ReductionRatio` (for some `Δ ≥ Δ₀` there is `r < δ Δ` with `IDSApprox Δ r`). Then `PEqNP`. `PEqNP` and `IDSApprox` are propositions.

## The decoder

`count S v` is the number of copies `(v, c)` in `S`. `decode R f` visits the vertices by decreasing `f` (`sortedList`) and takes a vertex when no vertex taken before is related to it (`pick`, `greedy`).

* `decode_ids`: for every `f` the result is an independent dominating set of a symmetric loopless graph.
* `decode_lift`: if `S` is an independent set of the occurrence graph containing `copies D` for an independent dominating set `D` of `A`, then `decode A (count S) = D`. The proof is `count_copies` (a vertex of `D` has count `k + 3`), `count_le_of_neighbor` (a vertex with a neighbour in `D` has count at most `k`, because the copies of colours `j - 1`, `j`, `j + 1` are adjacent to copies of the neighbour, `occ_prev`, `occ_same`, `occ_next`) and `foldl_eq_of_top`.
* `exists_lift`: for every independent dominating set `D` of `A` there is an independent dominating set of the occurrence graph containing `copies D`.
