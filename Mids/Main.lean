module

public import Mids.Basic
public import Mids.Occurrence
public import Mids.Decoder

@[expose] public section

/-!
# The maximal independent sets of the occurrence graph

Let `G` be a loopless symmetric graph with a proper edge coloring by `k + 3` colors. The occurrence
graph `B(G)` has maximum degree `4`, so every independent dominating set of `B(G)` is a
`4`-approximation (`occ_ratio_four`), and a maximal independent set exists (`occ_exists_ids`).
Its decoder is `decode` and returns an independent dominating set of `G` (`decode_ids`).
-/

open Finset
open scoped Classical

namespace Mids

variable {V : Type*} [Fintype V] {k : ℕ} {A : V → V → Prop} {col : V → V → Fin (k + 3)}

/-- The occurrence graph has an independent dominating set (any maximal independent set). -/
theorem occ_exists_ids (h : EdgeColored A col) :
    ∃ M : Finset (V × Fin (k + 3)), IsIDS (occ A col) M :=
  let ⟨M, _, hM⟩ := exists_ids_extending (R := occ A col) (fun x y hxy => occ_symm h hxy)
    (occ_irrefl h) (I := ∅) (fun x hx => absurd hx (notMem_empty x))
  ⟨M, hM⟩

end Mids
