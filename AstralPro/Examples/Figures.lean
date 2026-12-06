module

public import AstralPro.Examples.Decide

/-!
# The examples of Figures 1 and 7

Zhang et al. 2020, Figure 1 (the per-locus quartet score of a gene family tree of five yeast species)
and Figure 7 (anchors, and equivalence classes on a gene tree with two duplications).

Figure 1. Species `scas, sbay, smik, spar, scer = 0, …, 4`; the species tree
`(scas, (sbay, (smik, (spar, scer))))`. The gene tree `((A, u), (scas1, scas2))` with
`A = (sbay2, (spar2, (smik2, scer2)))`, `u = (sbay1, v)`, `v = (smik1, (spar1, scer1))`, its genes
numbered `sbay2, spar2, smik2, scer2, sbay1, smik1, spar1, scer1, scas1, scas2 = 0, …, 9`; the two
nodes `(A, u)` and `(scas1, scas2)` are duplications, the others speciations.

Figure 7(2). Species `a, b, c, d, e = 0, …, 4`. The gene tree
`z = ((x, y), (d1, (d3, e3)))` with `x = (a1, (b1, c1))`, `y = (a2, (b2, c2))`, its genes numbered
`a1, b1, c1, a2, b2, c2, d1, d3, e3 = 0, …, 8`; the nodes `(x, y)` and `(d1, (d3, e3))` are
duplications, the others speciations.

The statements are evaluated by the kernel (`decide +kernel`), on the restatements of the
definitions in `AstralPro.Examples.Decide`.
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics
open scoped FigDecide

namespace Figure1

/-- The gene tree of Figure 1 (the Challenge's `Figure1.geneTree`). -/
abbrev geneTree : GeneTree (Fin 5) := AstralProChallenge.Figure1.geneTree

/-- The species tree of Figure 1, by the sides of its splits. -/
abbrev speciesTree : Finset (Finset (Fin 5)) := AstralProChallenge.Figure1.speciesTree

/-- The gene tree of Figure 1 is a hierarchy, and each internal node is the union of its left and
right children. -/
private theorem oriented : geneTree.fig_Oriented := by
  unfold GeneTree.fig_Oriented
  rw [fig_isHierarchy_iff]
  decide +kernel

/-- The gene tree of Figure 1 is a tagged tree, and the species tree is binary. -/
theorem isTagged : geneTree.IsTagged ∧ IsBinaryTree speciesTree := by
  refine ⟨GeneTree.fig_isTagged oriented (by decide +kernel),
    {univ, {1, 2, 3, 4}, {2, 3, 4}, {3, 4}, {0}, {1}, {2}, {3}, {4}}, ?_, rfl, ?_⟩
  · rw [fig_isHierarchy_iff]
    decide +kernel
  · simp only [fig_childClusters_eq]
    decide +kernel

/-- **Figure 1, an SQ** (`fig1:sq`). The quartet `scas1, sbay1 | smik1, scer1` has the anchors `u` and
`v`, its anchor LCA is `u`, and it is an SQ. -/
theorem sq_example :
    geneTree.anchors {8, 4, 5, 7} = {{4, 5, 6, 7}, {5, 6, 7}} ∧
      geneTree.anchorLCA {8, 4, 5, 7} = {4, 5, 6, 7} ∧ geneTree.IsSQ {8, 4, 5, 7} := by
  rw [GeneTree.fig_anchors_eq oriented, GeneTree.fig_anchorLCA_eq oriented,
    GeneTree.fig_isSQ_iff]
  decide +kernel

/-- **The least common ancestors of its triples** (`fig1:lca`). The caption says that they are `u` or
`v`; they are `u` and the root, both speciations. -/
theorem lca_triples :
    (({8, 4, 5, 7} : Finset (Fin 10)).powersetCard 3).image geneTree.lcaOf = {univ, {4, 5, 6, 7}} := by
  rw [GeneTree.fig_lcaOf_eq]
  decide +kernel

/-- **Figure 1, a non-SQ** (`fig1:nonsq`). The quartet `scas1, sbay2 | smik1, scer1` has the anchors
`v` and the top duplication, which is the least common ancestor of three of its genes, so it is not an
SQ. -/
theorem nonSQ_example :
    geneTree.anchors {8, 0, 5, 7} = {{0, 1, 2, 3, 4, 5, 6, 7}, {5, 6, 7}} ∧
      geneTree.lcaOf {0, 5, 7} = {0, 1, 2, 3, 4, 5, 6, 7} ∧
      geneTree.spec {0, 1, 2, 3, 4, 5, 6, 7} = false ∧ ¬ geneTree.IsSQ {8, 0, 5, 7} := by
  rw [GeneTree.fig_anchors_eq oriented, GeneTree.fig_lcaOf_eq, GeneTree.fig_isSQ_iff]
  decide +kernel

/-- **Figure 1, an equivalence class** (`fig1:equiv`). `u` is the anchor LCA of both
`scas1, sbay1 | smik1, scer1` and `scas2, sbay1 | smik1, scer1`, which are equivalent. -/
theorem equivalent_example : geneTree.Equivalent {8, 4, 5, 7} {9, 4, 5, 7} := by
  rw [GeneTree.Equivalent, GeneTree.fig_anchorLCA_eq oriented, GeneTree.fig_anchorLCA_eq oriented]
  decide +kernel

/-- **Figure 1, the score** (`fig1:score`). The gene tree has ten equivalence classes of SQs, eight of
which match the species tree: its per-locus quartet score is `8`. -/
theorem score_example :
    #(geneTree.sqs.image fun Q => (geneTree.species Q, geneTree.anchorLCA Q)) = 10 ∧
      geneTree.plScore speciesTree = 8 := by
  rw [GeneTree.fig_plScore_eq oriented]
  simp only [GeneTree.fig_sqs_eq, GeneTree.fig_anchorLCA_eq oriented]
  decide +kernel

end Figure1

namespace Figure7

/-- The clusters of the gene tree of Figure 7(2). -/
def clusters : Finset (Finset (Fin 9)) :=
  {univ, {0, 1, 2, 3, 4, 5}, {0, 1, 2}, {1, 2}, {3, 4, 5}, {4, 5}, {6, 7, 8}, {7, 8},
    {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}}

/-- The left children, from the figure. -/
def left (U : Finset (Fin 9)) : Finset (Fin 9) :=
  if U = univ then {0, 1, 2, 3, 4, 5} else if U = {0, 1, 2, 3, 4, 5} then {0, 1, 2}
  else if U = {0, 1, 2} then {0} else if U = {1, 2} then {1} else if U = {3, 4, 5} then {3}
  else if U = {4, 5} then {4} else if U = {6, 7, 8} then {6} else if U = {7, 8} then {7} else ∅

/-- The gene tree of Figure 7(2). -/
abbrev geneTree : GeneTree (Fin 5) where
  m := 9
  clusters := clusters
  label := ![0, 1, 2, 0, 1, 2, 3, 3, 4]
  left := left
  spec U := !(decide (U = {0, 1, 2, 3, 4, 5}) || decide (U = {6, 7, 8}))

/-- The gene tree of Figure 7(2) is a hierarchy, and each internal node is the union of its left and
right children. -/
private theorem oriented : geneTree.fig_Oriented := by
  unfold GeneTree.fig_Oriented
  rw [fig_isHierarchy_iff]
  decide +kernel

/-- The gene tree of Figure 7(2) is a tagged tree. -/
theorem isTagged : geneTree.IsTagged :=
  GeneTree.fig_isTagged oriented (by decide +kernel)

/-- **Anchors of an SQ can be duplications** (`fig7:anchors`, Figure 7 and the note after Definition
3). The quartet `a1, b2, d1, e3` is an SQ anchored on the two duplications, with anchor LCA `z`. -/
theorem dup_anchors :
    geneTree.IsSQ {0, 4, 6, 8} ∧ geneTree.anchors {0, 4, 6, 8} = {{0, 1, 2, 3, 4, 5}, {6, 7, 8}} ∧
      geneTree.spec {0, 1, 2, 3, 4, 5} = false ∧ geneTree.spec {6, 7, 8} = false ∧
      geneTree.anchorLCA {0, 4, 6, 8} = univ := by
  rw [GeneTree.fig_isSQ_iff, GeneTree.fig_anchors_eq oriented, GeneTree.fig_anchorLCA_eq oriented]
  decide +kernel

/-- **The equivalence classes of Figure 7(2)** (`fig7:classes`). Three classes are anchored on `z`, on
the species `a, b, d, e`, `a, c, d, e` and `b, c, d, e`; two on `x` and two on `y`, on the species
`a, b, c, d` and `a, b, c, e`. -/
theorem classes :
    geneTree.sqs.image (fun Q => (geneTree.species Q, geneTree.anchorLCA Q)) =
      {({0, 1, 3, 4}, univ), ({0, 2, 3, 4}, univ), ({1, 2, 3, 4}, univ),
        ({0, 1, 2, 3}, {0, 1, 2}), ({0, 1, 2, 4}, {0, 1, 2}),
        ({0, 1, 2, 3}, {3, 4, 5}), ({0, 1, 2, 4}, {3, 4, 5})} := by
  simp only [GeneTree.fig_sqs_eq, GeneTree.fig_anchorLCA_eq oriented]
  decide +kernel

/-- **The classes anchored on `z`** (`fig7:classes-z`). Each has eight quartets, of the forms
`{aᵢ, bⱼ, d_k, e3}`, `{aᵢ, cⱼ, d_k, e3}`, `{bᵢ, cⱼ, d_k, e3}`, all with the balanced topology. -/
theorem classes_z :
    (∀ s ∈ ({{0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} : Finset (Finset (Fin 5))),
      #(geneTree.sqs.filter fun Q => geneTree.species Q = s ∧ geneTree.anchorLCA Q = univ) = 8) ∧
    ∀ Q ∈ geneTree.sqs, geneTree.anchorLCA Q = univ → ¬ geneTree.IsUnbalanced Q := by
  simp only [GeneTree.fig_sqs_eq, GeneTree.fig_anchorLCA_eq oriented,
    GeneTree.fig_isUnbalanced_iff oriented]
  decide +kernel

/-- **The classes anchored on `x` and `y`** (`fig7:classes-xy`). They have the unbalanced topology, and
`{a1, b1, c1, d1} ≡ {a1, b1, c1, d3}` and `{a2, b2, c2, d1} ≡ {a2, b2, c2, d3}`. -/
theorem classes_xy :
    geneTree.Equivalent {0, 1, 2, 6} {0, 1, 2, 7} ∧ geneTree.Equivalent {3, 4, 5, 6} {3, 4, 5, 7} ∧
      ∀ Q ∈ geneTree.sqs, geneTree.anchorLCA Q ≠ univ → geneTree.IsUnbalanced Q := by
  simp only [GeneTree.Equivalent, GeneTree.fig_sqs_eq, GeneTree.fig_anchorLCA_eq oriented,
    GeneTree.fig_isUnbalanced_iff oriented]
  decide +kernel

end Figure7

end AstralPro
