module

public import Astral.Approach.Tripartitions

/-!
# The two nodes of a quartet tree (Mirarab et al. 2014, Supplement, Lemma 1)

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30(17) (2014), i541-i548, Supplementary
Material, Section 1, Lemma 1: a quartet tree `x₁x₂|y₁y₂` induced by an unrooted binary tree maps to
exactly two nodes of the tree, one that separates `x₁` from `x₂` and one that separates `y₁` from
`y₂`. ASTRAL-Pro's Lemma 3 takes from it that exactly two tripartitions of the species tree imply a
quartet topology matching that of a quartet of a gene tree.

The lemma is formalized in lean4-astral, the repository of Mirarab et al. 2014 in the collection, as
`Astral.lemma1`; the statement here is proved from it.

## Conventions

As in lean4-astral: the tree `T` is given by the sides of its splits (`Phylogenetics.IsBinaryTree`);
a node is the partition of the species into the sides of its edges (`Astral.vertices`); the quartet
tree `s` maps to the node `P` when one of its cherries has its two species in two blocks of `P` and
the other cherry lies in the third block (`Astral.IsAnchoredAtVertex`); and `Astral.Separates P a b C`
says that `a` and `b` lie in two blocks of `P` and `C` in a third.
-/

@[expose] public section

namespace External.Mirarab2014

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Lemma 1** (`astral:supp:lemma1`, Mirarab et al. 2014, Supplement, Section 1), ASTRAL's
supplement Lemma 1, formalized in lean4-astral (`Astral.lemma1`). For each quartet tree `x₁x₂|y₁y₂`
induced by an unrooted binary tree `T`, there are exactly two nodes `u` and `v` of `T` where the
quartet tree maps: `Tri(u)` has `x₁` on one side, `x₂` on another side, and `y₁, y₂` on the third
side, and `Tri(v)` has `y₁` on one side, `y₂` on another side, and `x₁, x₂` on the third side. -/
theorem lemma1 {T : Finset (Finset X)} (hT : IsBinaryTree T) {s : QuartetTree X}
    (hs : Displays T s) {x₁ x₂ y₁ y₂ : X} (hx : ({x₁, x₂} : Finset X) ∈ s.val)
    (hy : ({y₁, y₂} : Finset X) ∈ s.val) (hxy : ({x₁, x₂} : Finset X) ≠ {y₁, y₂}) :
    ∃ u ∈ Astral.vertices T, ∃ v ∈ Astral.vertices T, u ≠ v ∧
      (∀ P ∈ Astral.vertices T, Astral.IsAnchoredAtVertex P s ↔ P = u ∨ P = v) ∧
      Astral.Separates u x₁ x₂ {y₁, y₂} ∧ Astral.Separates v y₁ y₂ {x₁, x₂} := by
  obtain ⟨u, v, huv, hf, hu, hv⟩ := Astral.lemma1 hT.isUnrootedTree hs hx hy hxy
  have hmem : ∀ P, P ∈ Astral.vertices T ∧ Astral.IsAnchoredAtVertex P s ↔ P = u ∨ P = v := by
    intro P
    have h := Finset.ext_iff.1 hf P
    simpa only [mem_filter, mem_insert, mem_singleton] using h
  refine ⟨u, ((hmem u).2 (Or.inl rfl)).1, v, ((hmem v).2 (Or.inr rfl)).1, huv, fun P hP => ?_,
    hu, hv⟩
  exact ⟨fun h => (hmem P).1 ⟨hP, h⟩, fun h => ((hmem P).2 h).2⟩

end External.Mirarab2014
