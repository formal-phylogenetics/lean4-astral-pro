module

public import AstralPro.Rooting.Claim1
public import AstralPro.Examples.Decide

/-!
# The per-locus score depends on rooting and on tagging

Zhang et al. 2020, after Definition 6: "Finally, note that although the PL quartet score depends on
rooting and tagging, it is robust to some changes in the root placement" (Claim 1); and the
Discussion: "despite being a quartet measure, it needs partially rooted trees". Two gene trees with
five genes and species `0, 1, 2, 3`:

* rooting: `G = (g2, ((g1, g3)ᴰ, (g0, g4)ᴰ))` with species `g0 ↦ 2, g1 ↦ 0, g2 ↦ 3, g3 ↦ 0,
  g4 ↦ 1`, two duplications, rerooted on the branch above `g0` (across a duplication), which gives
  `((g4, ((g1, g3)ᴰ, g2))ᴰ, g0)`; against the species tree `(1, ((0, 3), 2))` its score drops from `1`
  to `0`;
* tagging: `G = (g4, (((g0, g3)ᴰ, g1), g2)ᴰ)ᴰ` with species `g0 ↦ 0, g1 ↦ 2, g2 ↦ 2, g3 ↦ 3,
  g4 ↦ 1`; tagging its root as a speciation instead (both tags satisfy Definition 1) raises its score
  against the species tree `((3, 0), (1, 2))` from `0` to `1`.

The scores are evaluated by the kernel (`decide +kernel`), on the restatements of the definitions in
`AstralPro.Examples.Decide`. The per-locus score does not depend on the orientation of a gene tree
(`fig_plScore_congr`), so the rerooted tree is replaced by the explicit tree with the same clusters,
species and tags.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics
open scoped FigDecide

/-! ### Rerooting, with the instances of `FigDecide` -/

section Reroot

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- `nodePartition`, with the instances of `FigDecide`. -/
private def fig_nodePartition (H : Finset (Finset L)) (U : Finset L) : Finset (Finset L) :=
  if U = univ then fig_childClusters H U else insert Uᶜ (fig_childClusters H U)

private theorem fig_nodePartition_eq (H : Finset (Finset L)) (U : Finset L) :
    nodePartition H U = fig_nodePartition H U := by
  simp only [nodePartition, fig_nodePartition, fig_childClusters_eq]

/-- `rerootClusters`, with the instances of `FigDecide`. -/
private def fig_rerootClusters (H : Finset (Finset L)) (C : Finset L) : Finset (Finset L) :=
  insert univ ((unroot H).filter fun D => D ⊆ C ∨ D ⊆ Cᶜ)

private theorem fig_rerootClusters_eq (H : Finset (Finset L)) (C : Finset L) :
    rerootClusters H C = fig_rerootClusters H C := by
  unfold rerootClusters fig_rerootClusters
  congr

end Reroot

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The tags of `G.reroot C`, with the instances of `FigDecide`. -/
private def fig_rerootSpec (G : GeneTree X) (C U : Finset (Fin G.m)) : Bool :=
  if U = univ then true else
    decide (∃ V ∈ G.internal, V ≠ univ ∧
      fig_nodePartition G.clusters V = fig_nodePartition (fig_rerootClusters G.clusters C) U ∧
        G.spec V = true)

omit [Fintype X] [DecidableEq X] in
private theorem fig_reroot_spec_eq (G : GeneTree X) (C U : Finset (Fin G.m)) :
    (G.reroot C).spec U = fig_rerootSpec G C U := by
  simp only [GeneTree.reroot, fig_rerootSpec, fig_nodePartition_eq, fig_rerootClusters_eq]

omit [Fintype X] in
/-- The per-locus score of a gene tree depends only on its clusters, species and tags, not on its
orientation. -/
private theorem fig_plScore_congr {G₁ G₂ : GeneTree X} (hm : G₁.m = G₂.m)
    (hc : HEq G₁.clusters G₂.clusters) (hl : HEq G₁.label G₂.label) (hs : HEq G₁.spec G₂.spec)
    (T : Finset (Finset X)) : G₁.plScore T = G₂.plScore T := by
  obtain ⟨m₁, c₁, l₁, f₁, s₁⟩ := G₁
  obtain ⟨m₂, c₂, l₂, f₂, s₂⟩ := G₂
  dsimp only at hm hc hl hs
  subst hm
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hs
  rfl

omit [Fintype X] in
/-- A gene tree whose clusters form a hierarchy, with a choice `L U` of a child of each internal node
`U` (the other child being `U \ L U`), is tagged if its left children are children and its
speciations separate the species of `L U` and of `U \ L U`. -/
private theorem fig_isTagged_of_pair (G : GeneTree X) (L : Finset (Fin G.m) → Finset (Fin G.m))
    (hH : IsHierarchy G.clusters)
    (hL : ∀ U ∈ G.clusters, 2 ≤ #U → L U ∈ G.clusters ∧ U \ L U ∈ G.clusters ∧ L U ⊆ U)
    (hleft : ∀ U ∈ G.clusters, 2 ≤ #U → G.left U ∈ childClusters G.clusters U)
    (hspec : ∀ U ∈ G.clusters, 2 ≤ #U → G.spec U = true →
      Disjoint (G.species (L U)) (G.species (U \ L U))) : G.IsTagged where
  binary := ⟨hH, fun A hA h2 => ⟨L A, (hL A hA h2).1, A \ L A, (hL A hA h2).2.1, disjoint_sdiff,
    union_sdiff_of_subset (hL A hA h2).2.2⟩⟩
  left_mem := hleft
  disjoint_of_spec U hU h2 hs := by
    obtain ⟨hl, hr, hsub⟩ := hL U hU h2
    have hch := hleft U hU h2
    rw [hH.childClusters_eq_pair hl hr disjoint_sdiff (union_sdiff_of_subset hsub), mem_insert,
      mem_singleton] at hch
    rcases hch with h | h
    · rw [GeneTree.right, h]
      exact hspec U hU h2 hs
    · rw [GeneTree.right, h, sdiff_sdiff_right_self, inf_eq_right.2 hsub]
      exact (hspec U hU h2 hs).symm

omit [Fintype X] in
/-- `G.reroot C` is a tagged tree when its clusters `R` form a hierarchy, `C` is a child of its root,
each internal node `U` is the union of the clusters `L U` and `U \ L U`, and its speciations
separate the species of these two children. -/
private theorem fig_reroot_isTagged (G : GeneTree X) (C : Finset (Fin G.m))
    {R : Finset (Finset (Fin G.m))} {S : Finset (Fin G.m) → Bool}
    (L : Finset (Fin G.m) → Finset (Fin G.m)) (hR : rerootClusters G.clusters C = R)
    (hS : ∀ U, fig_rerootSpec G C U = S U) (hH : IsHierarchy R)
    (hL : ∀ U ∈ R, 2 ≤ #U → L U ∈ R ∧ U \ L U ∈ R ∧ L U ⊆ U) (hC : C ∈ childClusters R univ)
    (hspec : ∀ U ∈ R, 2 ≤ #U → S U = true → Disjoint (G.species (L U)) (G.species (U \ L U))) :
    (G.reroot C).IsTagged := by
  subst hR
  refine fig_isTagged_of_pair (G.reroot C) L hH hL ?_ ?_
  · intro U hU h2
    simp only [GeneTree.reroot]
    split_ifs with hu h
    · subst hu
      exact hC
    · exact h.choose_spec
    · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #U)
      obtain ⟨B, hB, -⟩ := hH.exists_mem_childClusters h2 hx
      exact absurd ⟨B, hB⟩ h
  · intro U hU h2 hs
    rw [show (G.reroot C).spec U = S U from (fig_reroot_spec_eq G C U).trans (hS U)] at hs
    exact hspec U hU h2 hs

/-! ### Rooting -/

namespace FigRooting

/-- The clusters of the gene tree `(g2, ((g1, g3)ᴰ, (g0, g4)ᴰ))`. -/
private def clusters : Finset (Finset (Fin 5)) :=
  {univ, {0, 1, 3, 4}, {1, 3}, {0, 4}, {0}, {1}, {2}, {3}, {4}}

/-- Its left children. -/
private def left (U : Finset (Fin 5)) : Finset (Fin 5) :=
  if U = univ then {2} else if U = {0, 1, 3, 4} then {1, 3} else if U = {1, 3} then {1}
  else if U = {0, 4} then {0} else ∅

/-- The gene tree `(g2, ((g1, g3)ᴰ, (g0, g4)ᴰ))`, with the species `g0 ↦ 2, g1 ↦ 0, g2 ↦ 3,
g3 ↦ 0, g4 ↦ 1`. -/
private abbrev geneTree : GeneTree (Fin 4) where
  m := 5
  clusters := clusters
  label := ![2, 0, 3, 0, 1]
  left := left
  spec U := !(decide (U = {1, 3}) || decide (U = {0, 4}))

/-- The clusters of the rerooted tree `((g4, ((g1, g3)ᴰ, g2))ᴰ, g0)`. -/
private def rerootedClusters : Finset (Finset (Fin 5)) :=
  {univ, {1, 2, 3, 4}, {1, 2, 3}, {1, 3}, {0}, {1}, {2}, {3}, {4}}

/-- Its left children. -/
private def rerootedLeft (U : Finset (Fin 5)) : Finset (Fin 5) :=
  if U = univ then {0} else if U = {1, 2, 3, 4} then {4} else if U = {1, 2, 3} then {1, 3}
  else if U = {1, 3} then {1} else ∅

/-- The rerooted tree `((g4, ((g1, g3)ᴰ, g2))ᴰ, g0)` with its tags as `GeneTree.reroot` gives them:
the root and `{g1, g2, g3}` are speciations. -/
private abbrev rerooted : GeneTree (Fin 4) where
  m := 5
  clusters := rerootedClusters
  label := ![2, 0, 3, 0, 1]
  left := rerootedLeft
  spec U := decide (U = univ) || decide (U = {1, 2, 3})

/-- The species tree `(1, ((0, 3), 2))`, by the sides of its splits. -/
private def speciesTree : Finset (Finset (Fin 4)) :=
  unroot {univ, {0, 2, 3}, {0, 3}, {0}, {1}, {2}, {3}}

private theorem oriented : geneTree.fig_Oriented := by
  unfold GeneTree.fig_Oriented
  rw [fig_isHierarchy_iff]
  decide +kernel

private theorem rerooted_oriented : rerooted.fig_Oriented := by
  unfold GeneTree.fig_Oriented
  rw [fig_isHierarchy_iff]
  decide +kernel

private theorem reroot_clusters :
    fig_rerootClusters geneTree.clusters {0} = rerooted.clusters := by
  decide +kernel

private theorem reroot_spec : ∀ U, fig_rerootSpec geneTree {0} U = rerooted.spec U := by
  decide +kernel

private theorem reroot_isTagged : (geneTree.reroot {0}).IsTagged := by
  refine fig_reroot_isTagged _ _ rerootedLeft ((fig_rerootClusters_eq _ _).trans reroot_clusters)
    reroot_spec ?_ ?_ ?_ ?_
  · rw [fig_isHierarchy_iff]
    decide +kernel
  · decide +kernel
  · rw [fig_childClusters_eq]
    decide +kernel
  · decide +kernel

private theorem isBinaryTree : IsBinaryTree speciesTree := by
  refine ⟨{univ, {0, 2, 3}, {0, 3}, {0}, {1}, {2}, {3}}, ?_, rfl, ?_⟩
  · rw [fig_isHierarchy_iff]
    decide +kernel
  · simp only [fig_childClusters_eq]
    decide +kernel

end FigRooting

/-- **The score depends on rooting** (`def6:depends`). A tagged gene tree and a rerooting of it, also
a tagged tree, with different per-locus scores against a binary species tree. -/
theorem score_depends_on_rooting :
    ∃ (G : GeneTree (Fin 4)) (C : Finset (Fin G.m)) (T : Finset (Finset (Fin 4))),
      G.IsTagged ∧ (G.reroot C).IsTagged ∧ IsBinaryTree T ∧
        (G.reroot C).plScore T ≠ G.plScore T := by
  open FigRooting in
  refine ⟨geneTree, {0}, speciesTree, GeneTree.fig_isTagged oriented (by decide +kernel),
    reroot_isTagged, isBinaryTree, ?_⟩
  have hc : HEq (geneTree.reroot {0}).clusters rerooted.clusters :=
    heq_of_eq ((fig_rerootClusters_eq _ _).trans reroot_clusters)
  have hs : HEq (geneTree.reroot {0}).spec rerooted.spec := by
    apply heq_of_eq
    funext U
    exact (fig_reroot_spec_eq geneTree {0} U).trans (reroot_spec U)
  rw [fig_plScore_congr (G₁ := geneTree.reroot {0}) (G₂ := rerooted) rfl hc HEq.rfl hs,
    GeneTree.fig_plScore_eq rerooted_oriented, GeneTree.fig_plScore_eq oriented]
  decide +kernel

/-! ### Tagging -/

namespace FigTagging

/-- The clusters of the gene tree `(g4, (((g0, g3), g1), g2))`. -/
private def clusters : Finset (Finset (Fin 5)) :=
  {univ, {0, 1, 2, 3}, {0, 1, 3}, {0, 3}, {0}, {1}, {2}, {3}, {4}}

/-- Its left children. -/
private def left (U : Finset (Fin 5)) : Finset (Fin 5) :=
  if U = univ then {4} else if U = {0, 1, 2, 3} then {0, 1, 3} else if U = {0, 1, 3} then {0, 3}
  else if U = {0, 3} then {0} else ∅

/-- The gene tree `(g4, (((g0, g3)ᴰ, g1), g2)ᴰ)ᴰ`, with the species `g0 ↦ 0, g1 ↦ 2, g2 ↦ 2,
g3 ↦ 3, g4 ↦ 1`. -/
private abbrev geneTree : GeneTree (Fin 4) where
  m := 5
  clusters := clusters
  label := ![0, 2, 2, 3, 1]
  left := left
  spec U := !(decide (U = univ) || decide (U = {0, 1, 2, 3}) || decide (U = {0, 3}))

/-- The same tree with its root tagged as a speciation. -/
private abbrev geneTree' : GeneTree (Fin 4) where
  m := 5
  clusters := clusters
  label := ![0, 2, 2, 3, 1]
  left := left
  spec U := !(decide (U = {0, 1, 2, 3}) || decide (U = {0, 3}))

/-- The species tree `((3, 0), (1, 2))`, by the sides of its splits. -/
private def speciesTree : Finset (Finset (Fin 4)) :=
  unroot {univ, {0, 3}, {1, 2}, {0}, {1}, {2}, {3}}

private theorem oriented : geneTree.fig_Oriented := by
  unfold GeneTree.fig_Oriented
  rw [fig_isHierarchy_iff]
  decide +kernel

private theorem oriented' : geneTree'.fig_Oriented := oriented

private theorem isBinaryTree : IsBinaryTree speciesTree := by
  refine ⟨{univ, {0, 3}, {1, 2}, {0}, {1}, {2}, {3}}, ?_, rfl, ?_⟩
  · rw [fig_isHierarchy_iff]
    decide +kernel
  · simp only [fig_childClusters_eq]
    decide +kernel

end FigTagging

/-- **The score depends on tagging** (`def6:depends`). Two tagged gene trees with the same clusters,
species and orientation, differing only in the tag of their root, with different per-locus scores
against a binary species tree. -/
theorem score_depends_on_tagging :
    ∃ (G G' : GeneTree (Fin 4)) (T : Finset (Finset (Fin 4))),
      G.IsTagged ∧ G'.IsTagged ∧ G.m = G'.m ∧ HEq G.clusters G'.clusters ∧ HEq G.label G'.label ∧
        IsBinaryTree T ∧ G.plScore T ≠ G'.plScore T := by
  open FigTagging in
  refine ⟨geneTree, geneTree', speciesTree, GeneTree.fig_isTagged oriented (by decide +kernel),
    GeneTree.fig_isTagged oriented' (by decide +kernel), rfl, HEq.rfl, HEq.rfl, isBinaryTree, ?_⟩
  rw [GeneTree.fig_plScore_eq oriented, GeneTree.fig_plScore_eq oriented']
  decide +kernel

end AstralPro
