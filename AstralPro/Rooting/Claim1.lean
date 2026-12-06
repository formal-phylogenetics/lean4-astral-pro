module

public import AstralPro.Score.Defs

/-!
# Claim 1: the per-locus score needs only a partially correct root

Zhang et al. 2020, "Per-Locus Quartet Score", Claim 1: "If all nodes on the path between the root `r`
and a node `u` are tagged as speciations, changing the root to any branch on the path does not alter
the PL quartet score." The supplement's sketch states it for a branch whose upper end and every node
above it are speciations (`claim1_general`).

## Rerooting

Rerooting `G` on the branch above its cluster `C` gives the rooted tree whose root has the children
`C` and its complement, and whose other clusters are the sides of the splits of `G` contained in one
of them (`rerootClusters`). Each node of the unrooted tree keeps its tag: a node is identified by its
partition of the genes into the sides of its edges (`nodePartition`). The old root, of degree two,
disappears, and the new root is tagged as a speciation.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The partition of the leaves at the node `U` of a rooted tree `H`: its children, and the rest of
the leaves unless `U` is the root. -/
def nodePartition {L : Type*} [Fintype L] [DecidableEq L] (H : Finset (Finset L)) (U : Finset L) :
    Finset (Finset L) :=
  if U = univ then childClusters H U else insert Uᶜ (childClusters H U)

/-- The clusters of the rooted tree `H` rerooted on the branch above its cluster `C`. -/
def rerootClusters {L : Type*} [Fintype L] [DecidableEq L] (H : Finset (Finset L)) (C : Finset L) :
    Finset (Finset L) :=
  insert univ ((unroot H).filter fun D => D ⊆ C ∨ D ⊆ Cᶜ)

namespace GeneTree

/-- `G` rerooted on the branch above its cluster `C`. Each node keeps its tag, the new root is a
speciation with left child `C`, and each other node has one of its children as its left child. -/
def reroot (G : GeneTree X) (C : Finset (Fin G.m)) : GeneTree X where
  m := G.m
  clusters := rerootClusters G.clusters C
  label := G.label
  left U := if U = univ then C else
    if h : (childClusters (rerootClusters G.clusters C) U).Nonempty then h.choose else ∅
  spec U := if U = univ then true else
    decide (∃ V ∈ G.internal, V ≠ univ ∧
      nodePartition G.clusters V = nodePartition (rerootClusters G.clusters C) U ∧ G.spec V = true)

variable {G : GeneTree X}

/-- **Claim 1, the supplement's form** (`claim1:general`). If every internal node strictly above the cluster
`C` is a speciation (the upper end of the branch above `C` and the path from it to the root),
rerooting `G` on the branch above `C` gives a tagged tree with the same per-locus score with respect
to every species tree. -/
theorem claim1_general (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true) :
    (G.reroot C).IsTagged ∧ ∀ T : Finset (Finset X), (G.reroot C).plScore T = G.plScore T := by
  sorry

/-- **Claim 1** (`claim1`). If all the nodes on the path between the root and the node `U` are tagged
as speciations, rerooting `G` on any branch of that path, the branch above a cluster `C` with
`U ⊆ C ≠ S`, gives a tagged tree with the same per-locus score with respect to every species tree. -/
theorem claim1 (hG : G.IsTagged) {U C : Finset (Fin G.m)} (hU : U ∈ G.clusters)
    (hpath : ∀ V ∈ G.internal, U ⊆ V → G.spec V = true) (hC : C ∈ G.clusters) (hUC : U ⊆ C)
    (hCu : C ≠ univ) :
    (G.reroot C).IsTagged ∧ ∀ T : Finset (Finset X), (G.reroot C).plScore T = G.plScore T := by
  sorry

end GeneTree

end AstralPro
