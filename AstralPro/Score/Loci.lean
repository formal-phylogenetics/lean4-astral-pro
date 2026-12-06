module

public import AstralPro.Score.Quartets

/-!
# Proposition 2: loci

Zhang et al. 2020, "Notations and Definitions" and Proposition 2. Each duplication creates a new
genomic locus, and each locus but the original one has a parent locus, in which the duplication
happened. Each node of a gene tree, an ancestral or present-day gene, belongs to a locus: the
children of a speciation node stay in the locus of their parent, and at a duplication node one
child stays in the locus of its parent while the other is in a new locus, whose parent is the
locus of the duplication (`IsLocusHistory`). Proposition 2: the genes of an SQ below its anchor LCA
`w` all trace back, at the time of the speciation `w`, to the locus of `w`.
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

/-- The loci `locus U` of the nodes `U` of the tagged tree `G`, with the parent of each locus
(`none` for the original locus), as the tags of `G` say: the children of a speciation node are in
its locus, and of the two children of a duplication node one is in its locus and the other in a
locus whose parent is its locus. -/
structure IsLocusHistory (G : GeneTree X) {Λ : Type*} (locus : Finset (Fin G.m) → Λ)
    (parent : Λ → Option Λ) : Prop where
  spec_child : ∀ U ∈ G.internal, G.spec U = true → ∀ C ∈ childClusters G.clusters U,
    locus C = locus U
  dup_child : ∀ U ∈ G.internal, G.spec U = false → ∃ C ∈ childClusters G.clusters U,
    ∃ C' ∈ childClusters G.clusters U, C ≠ C' ∧ locus C = locus U ∧ parent (locus C') = some (locus U)

/-- The locus `ℓ` is an ancestor of the locus `ℓ'`, or `ℓ' = ℓ`: following parents from `ℓ'` leads
to `ℓ`. -/
def LocusAncestor {Λ : Type*} (parent : Λ → Option Λ) (ℓ ℓ' : Λ) : Prop :=
  Relation.ReflTransGen (fun a b => parent b = some a) ℓ ℓ'

/-- **Proposition 2** (`prop2`). In a correctly rooted and tagged tree, with the loci of its nodes,
the genes of an SQ `Q` below its anchor LCA `w` (three of them when `Q ◁ G`, four when `Q ⊥ G`) are
all in loci that descend from the locus of `w`: at the time of the speciation `w`, they share the
ancestral locus of `w`. This holds for every SQ of an equivalence class, since they share `w`. -/
theorem prop2 {G : GeneTree X} (hG : G.IsTagged) {Λ : Type*} {locus : Finset (Fin G.m) → Λ}
    {parent : Λ → Option Λ} (hL : G.IsLocusHistory locus parent) {Q : Finset (Fin G.m)}
    (hQ : G.IsSQ Q) :
    #(Q.filter (· ∈ G.anchorLCA Q)) = (if G.IsUnbalanced Q then 3 else 4) ∧
      ∀ x ∈ Q, x ∈ G.anchorLCA Q → LocusAncestor parent (locus (G.anchorLCA Q)) (locus {x}) := by
  sorry

end GeneTree

end AstralPro
