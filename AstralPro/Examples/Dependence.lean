module

public import AstralPro.Rooting.Claim1
public import AstralPro.Examples.Decide

/-!
# The per-locus score depends on rooting and on tagging

Zhang et al. 2020, after Definition 6: "Finally, note that although the PL quartet score depends on
rooting and tagging, it is robust to some changes in the root placement" (Claim 1); and the
Discussion: "despite being a quartet measure, it needs partially rooted trees". Two gene trees with
five genes and species `0, 1, 2, 3`:

* rooting: `G = ((g2), ((g1, g3)ᴰ, (g0, g4)ᴰ))` with species `g0 ↦ 2, g1 ↦ 0, g2 ↦ 3, g3 ↦ 0,
  g4 ↦ 1`, two duplications, rerooted on the branch above `g0` (across a duplication); against the
  species tree `(1, ((0, 3), 2))` its score drops from `1` to `0`;
* tagging: `G = (g4, ((g0, g3)ᴰ, g1), g2)ᴰ)ᴰ` with species `g0 ↦ 0, g1 ↦ 2, g2 ↦ 2, g3 ↦ 3,
  g4 ↦ 1`; tagging its root as a speciation instead (both tags satisfy Definition 1) raises its score
  against the species tree `((3, 0), (1, 2))` from `0` to `1`.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

/-- **The score depends on rooting** (`def6:depends`). A tagged gene tree and a rerooting of it, also
a tagged tree, with different per-locus scores against a binary species tree. -/
theorem score_depends_on_rooting :
    ∃ (G : GeneTree (Fin 4)) (C : Finset (Fin G.m)) (T : Finset (Finset (Fin 4))),
      G.IsTagged ∧ (G.reroot C).IsTagged ∧ IsBinaryTree T ∧
        (G.reroot C).plScore T ≠ G.plScore T := by
  sorry

/-- **The score depends on tagging** (`def6:depends`). Two tagged gene trees with the same clusters,
species and orientation, differing only in the tag of their root, with different per-locus scores
against a binary species tree. -/
theorem score_depends_on_tagging :
    ∃ (G G' : GeneTree (Fin 4)) (T : Finset (Finset (Fin 4))),
      G.IsTagged ∧ G'.IsTagged ∧ G.m = G'.m ∧ HEq G.clusters G'.clusters ∧ HEq G.label G'.label ∧
        IsBinaryTree T ∧ G.plScore T ≠ G'.plScore T := by
  sorry

end AstralPro
