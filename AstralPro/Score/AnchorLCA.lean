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

set_option linter.unusedSectionVars false in
/-- **The anchor LCA is the LCA of three or four genes** (`prop1:anchorLCA`, the supplement's proof
of Proposition 1). The anchor LCA of a quartet is the least common ancestor of the genes of `Q` below
it: three of them when `Q ◁ G`, all four when `Q ⊥ G`. -/
theorem anchorLCA_eq_lcaOf (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    G.anchorLCA Q = G.lcaOf (Q.filter (· ∈ G.anchorLCA Q)) ∧
      #(Q.filter (· ∈ G.anchorLCA Q)) = if G.IsUnbalanced Q then 3 else 4 := by
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG hQ
  have hW₁W := (mem_childClusters.1 hW₁).2.1.subset
  have hW₂W := (mem_childClusters.1 hW₂).2.1.subset
  have hdisj := hG.binary.1.disjoint_of_mem_childClusters hW₁ hW₂ hne
  have hac : a ≠ c := fun e => disjoint_left.1 hdisj ha (e ▸ hc)
  have hbc : b ≠ c := fun e => disjoint_left.1 hdisj hb (e ▸ hc)
  rcases hd with hd | ⟨hcd, hd⟩
  · -- `(((a, b), c), d)`: the genes below `w` are `a, b, c`, and `w` is their least common ancestor
    obtain ⟨h3, -, -, -, -, hunb, hw⟩ := quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd
    have hT : ({a, b, c, d} : Finset (Fin G.m)).filter (· ∈ W) = {a, b, c} := by
      simp [filter_insert, filter_singleton, hW₁W ha, hW₁W hb, hW₂W hc, hd]
    rw [hw, hT, h3, ite_eq_left hunb]
    exact ⟨rfl, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩⟩
  · -- `((a, b), (c, d))`: the four genes are below `w`, their least common ancestor
    obtain ⟨h3, -, -, -, -, -, -, hnot, hw⟩ :=
      quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd
    have hQW : ({a, b, c, d} : Finset (Fin G.m)) ⊆ W := by
      simp [insert_subset_iff, hW₁W ha, hW₁W hb, hW₂W hc, hW₂W hd]
    rw [hw, filter_true_of_mem fun x hx => hQW hx, ite_eq_right hnot]
    refine ⟨Subset.antisymm ?_ (lca_subset hW hQW), hQ⟩
    rw [← h3]
    exact lca_mono _ (by simp [insert_subset_iff])

set_option linter.unusedSectionVars false in
/-- **The anchor LCA of an SQ is a speciation** (`fig7:w-spec`, Figure 7 and the supplement's proof
of Proposition 1). -/
theorem spec_anchorLCA (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) :
    G.anchorLCA Q ∈ G.internal ∧ G.spec (G.anchorLCA Q) = true := by
  -- the anchor LCA `w` is the least common ancestor of three genes `a, b, c` of `Q` (in the
  -- balanced case that of all four, which is that of `a, b, c`), so it is a speciation by
  -- Definition 2
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG hQ.1
  have hw : G.anchorLCA {a, b, c, d} = W ∧ G.lcaOf {a, b, c} = W := by
    rcases hd with hd | ⟨hcd, hd⟩
    · obtain ⟨h3, -, -, -, -, -, hw⟩ := quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd
      exact ⟨hw, h3⟩
    · obtain ⟨h3, -, -, -, -, -, -, -, hw⟩ :=
        quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd
      exact ⟨hw, h3⟩
  have hdisj := hG.binary.1.disjoint_of_mem_childClusters hW₁ hW₂ hne
  have hac : a ≠ c := fun e => disjoint_left.1 hdisj ha (e ▸ hc)
  have hbc : b ≠ c := fun e => disjoint_left.1 hdisj hb (e ▸ hc)
  rw [hw.1]
  refine ⟨mem_filter.2 ⟨hW, quartets_two_le_card hG hW₁⟩, ?_⟩
  rw [← hw.2]
  exact hQ.2.2 {a, b, c} (by simp [insert_subset_iff])
    (card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)

end GeneTree

end AstralPro
