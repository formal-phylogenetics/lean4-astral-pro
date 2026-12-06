module

public import AstralPro.Score.Quartets

/-!
# The anchor LCA of an SQ

Zhang et al. 2020, Figure 7: "Although `w` has to be a speciation for `Q` to be considered a SQ,
`u` and `v` (when different from `w`) can be either speciation or duplication"; and the supplement's
proof of Proposition 1: "anchor LCA is the LCA of three (if `Q ◁ G`) or four (if `Q ⊥ G`) of the
quartet leaves; thus, by Definition 2, `w` is a speciation node".
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

variable {G : GeneTree X}

/-- **The anchor LCA is the LCA of three or four genes** (`prop1:anchorLCA`, the supplement's proof
of Proposition 1). The anchor LCA of a quartet is the least common ancestor of the genes of `Q` below
it: three of them when `Q ◁ G`, all four when `Q ⊥ G`. -/
theorem anchorLCA_eq_lcaOf (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    G.anchorLCA Q = G.lcaOf (Q.filter (· ∈ G.anchorLCA Q)) ∧
      #(Q.filter (· ∈ G.anchorLCA Q)) = if G.IsUnbalanced Q then 3 else 4 := by
  sorry

/-- **The anchor LCA of an SQ is a speciation** (`fig7:w-spec`, Figure 7 and the supplement's proof
of Proposition 1). -/
theorem spec_anchorLCA (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) :
    G.anchorLCA Q ∈ G.internal ∧ G.spec (G.anchorLCA Q) = true := by
  sorry

end GeneTree

end AstralPro
