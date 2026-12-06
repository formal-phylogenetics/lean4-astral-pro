module

public import AstralPro.GDL.Prop3

/-!
# Algorithm 1 can miss the root

Zhang et al. 2020, Discussion: "The algorithm we use is not guaranteed to find the correct tags or
the root under complex scenarios involving gene duplication and subsequent losses." The tags:
`tagging_can_fail` (`AstralPro.GDL.Prop3`). The root: on the species tree `((0, 1), 2)`, a
duplication above the root followed by the loss of species `2` in one copy and of species `0` in the
other gives the gene tree `((a₀, b₁), (b₁', c₂))` rooted at the duplication; rooting it there costs
three events (a duplication whose children have the species `{0, 1}` and `{1, 2}`, neither containing
the other), and rooting it on the pendant edge of `a₀` costs two, so `TAGANDROOT` never returns the
true root.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

/-- **Rooting can fail** (`disc:root`). A gene family of positive probability under GDL whose correct
root is not a rooting that Algorithm 1 can return: rooting its unrooted gene tree on the branch above
either child of the true root does not minimize the number of duplications and losses. -/
theorem rooting_can_fail :
    ∃ (M : GDLModel (Fin 3)) (h : History), M.condLaw h ≠ 0 ∧
      ∀ C ∈ childClusters (M.obs h).clusters univ,
        ¬ IsTagAndRootOutput (unroot (M.obs h).clusters) (M.obs h).label C := by
  sorry

end AstralPro
