module

public import AstralPro.Score.Defs

/-!
# Anchors, topologies, speciation-driven quartets, and Proposition 1

Zhang et al. 2020, Materials and Methods: a quartet of a binary rooted tree has exactly two anchors
(`card_anchors`) and one of two rooted topologies (`topologies`); Definition 2's second form of
the SQs (`isSQ_iff`); Proposition 1, equivalent SQs have isomorphic species trees (`prop1`); and
Lemma 1, mapping from left is a property of the equivalence class (`lemma1`).
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

variable {G : GeneTree X}

/-- `G|Q`: the rooted tree that `G` induces on the genes `Q`, by its clusters. -/
def restrict (G : GeneTree X) (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  (G.clusters.filter fun C => (C ∩ Q).Nonempty).image (· ∩ Q)

/-- **The anchors** (`mm:anchors`, "Notations and Definitions"). The subtree of a binary rooted tree
spanned by a quartet `Q` has exactly two nodes of degree three, the anchors of `Q`. -/
theorem card_anchors (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    #(G.anchors Q) = 2 := by
  sorry

/-- **The two topologies** (`mm:topologies`, "Notations and Definitions"). Up to the names of its
genes, the rooted tree `G|Q` that a binary rooted tree induces on a quartet `Q = {a, b, c, d}` is the
unbalanced `(((a, b), c), d)`, when one anchor descends from the other (`Q ◁ G`), or the balanced
`((a, b), (c, d))`, otherwise (`Q ⊥ G`). -/
theorem topologies (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    (G.IsUnbalanced Q ∧ ∃ a b c d, Q = {a, b, c, d} ∧
        G.restrict Q = {Q, {a, b, c}, {a, b}, {a}, {b}, {c}, {d}}) ∨
      (¬ G.IsUnbalanced Q ∧ ∃ a b c d, Q = {a, b, c, d} ∧
        G.restrict Q = {Q, {a, b}, {c, d}, {a}, {b}, {c}, {d}}) := by
  sorry

/-- **Definition 2, its second form** (`def2:equiv`). A quartet with topology `ab|cd` on `G` (some
node of `G` holds exactly `a, b`, or exactly `c, d`, of the quartet) is an SQ exactly when its genes
are in four different species and the least common ancestor of either `a` or `b` with either `c` or
`d` is tagged as a speciation. -/
theorem isSQ_iff (hG : G.IsTagged) {a b c d : Fin G.m} (hQ : #({a, b, c, d} : Finset (Fin G.m)) = 4)
    (htop : ∃ C ∈ G.clusters, C ∩ {a, b, c, d} = {a, b} ∨ C ∩ {a, b, c, d} = {c, d}) :
    G.IsSQ {a, b, c, d} ↔ #(G.species {a, b, c, d}) = 4 ∧
      ∀ x ∈ ({a, b} : Finset (Fin G.m)), ∀ y ∈ ({c, d} : Finset (Fin G.m)),
        G.spec (G.lcaOf {x, y}) = true := by
  sorry

/-- **Proposition 1** (`prop1`). Equivalent SQs `Q₁`, `Q₂` of a tagged tree have the same tree on
species: `Ω(G|Q₁)` and `Ω(G|Q₂)` are isomorphic. -/
theorem prop1 (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁) (h₂ : G.IsSQ Q₂)
    (h : G.Equivalent Q₁ Q₂) : G.speciesClusters Q₁ = G.speciesClusters Q₂ := by
  sorry

/-- **Proposition 1, unrooted** (`prop1:unrooted`). Equivalent SQs have the same unrooted topology on
species, so one matches a species tree exactly when the other does. -/
theorem geneSides_eq_of_equivalent (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁)
    (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) : G.geneSides Q₁ = G.geneSides Q₂ := by
  sorry

/-- **Lemma 1** (`lemma1`). If `Q₁ ≡ Q₂` and `Q₁ →^w P` then `Q₂ →^w P`. -/
theorem lemma1 (hG : G.IsTagged) {Q₁ Q₂ w : Finset (Fin G.m)} {P : Finset (Finset X)}
    (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) (h₁ : G.MapsLeft w P Q₁) : G.MapsLeft w P Q₂ := by
  sorry

/-- **The note after Definition 5** (`def5:missing`). A gene tree with no gene in the species `x`
contributes no quartet with `x`: every equivalence class that its score counts avoids `x`. -/
theorem not_mem_of_mem_classes (T : Finset (Finset X)) {x : X} (hx : ∀ g, G.label g ≠ x)
    {p : Finset X × Finset (Fin G.m)}
    (hp : p ∈ (G.sqs.filter (G.Matches T)).image fun Q => (G.species Q, G.anchorLCA Q)) :
    x ∉ p.1 := by
  sorry

end GeneTree

end AstralPro
