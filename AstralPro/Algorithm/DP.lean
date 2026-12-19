module

public import Phylogenetics.Tree.AstralDP

/-!
# ASTRAL's dynamic program with any weight of tripartitions

Mirarab et al. 2014, Section 2, recursion (2) of Zhang et al. 2020: for a set `𝒞` of allowed
clusters,
`V(A) = max_{(A', A \ A') ∈ Y} V(A') + V(A \ A') + W(A' | A \ A' | S \ A)`, `V({a}) = 0`,
and backtracking from `V(S)` gives the output tree. Zhang et al. replace ASTRAL's weight `W` by
`w_pro`, which is not a sum of weights of quartet trees, so the recursion is taken for any weight
`W` of ordered tripartitions, symmetric in its first two parts: lean4-phylogenetics's recursion over
allowed clusters, `Phylogenetics.clusterValue`, with its optimal splits
`Phylogenetics.clusterOptimalSplits`, its backtracking `Phylogenetics.IsClusterTraceback`, the
weights of a node and of a tree `Phylogenetics.clusterNodeWeight` and
`Phylogenetics.clusterTreeWeight`, and its correctness `Phylogenetics.clusterValue_spec` and
`Phylogenetics.isClusterTraceback_of_eq`. `Phylogenetics.astralValue` is the case
`W = tripartitionWeight w` (`Phylogenetics.astralValue_eq_clusterValue`).

The names of this file are deprecated aliases of these. The binary rooted trees with clusters in
`𝒞` (`Phylogenetics.IsBinaryClusterTree`) and the allowed splits (`Phylogenetics.astralSplits`)
are those of `Phylogenetics.Tree.AstralDP`.
-/

@[expose] public noncomputable section

namespace AstralPro

@[deprecated (since := "2026-12-14")] alias dpValue := Phylogenetics.clusterValue

@[deprecated (since := "2026-12-14")] alias dpOptimalSplits := Phylogenetics.clusterOptimalSplits

@[deprecated (since := "2026-12-14")] alias IsDPTraceback := Phylogenetics.IsClusterTraceback

@[deprecated (since := "2026-12-14")] alias dpNodeWeight := Phylogenetics.clusterNodeWeight

@[deprecated (since := "2026-12-14")] alias dpTreeWeight := Phylogenetics.clusterTreeWeight

@[deprecated (since := "2026-12-14")] alias dpValue_spec := Phylogenetics.clusterValue_spec

@[deprecated (since := "2026-12-14")] alias isDPTraceback_of_eq :=
  Phylogenetics.isClusterTraceback_of_eq

end AstralPro
