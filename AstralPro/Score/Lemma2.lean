module

public import AstralPro.Score.Quartets

/-!
# Lemma 2: counting the SQ classes mapped from left

Zhang et al. 2020, "Weight Calculation", Lemma 2 and formula (3), with its proof in the supplement
(equations (S1), (S2)): for a speciation node `w` with left child `w₁` and right child `w₂` and a
tripartition `P`, the number of SQ classes anchored at `w` and mapped from left to `P` is
`QI_pro(P, M_w)`.
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `(P₁|P₂|P₃)` is a tripartition of the species: three nonempty, pairwise disjoint parts that cover
`X`. -/
structure IsTripartition (P₁ P₂ P₃ : Finset X) : Prop where
  nonempty₁ : P₁.Nonempty
  nonempty₂ : P₂.Nonempty
  nonempty₃ : P₃.Nonempty
  disjoint₁₂ : Disjoint P₁ P₂
  disjoint₁₃ : Disjoint P₁ P₃
  disjoint₂₃ : Disjoint P₂ P₃
  cover : P₁ ∪ P₂ ∪ P₃ = univ

namespace GeneTree

variable {G : GeneTree X}

/-- **Lemma 2** (`lemma2`, formula (3)). For a speciation node `w` of `G`, with left child `w₁` and
right child `w₂`, and a tripartition `P`, the number of SQ classes with anchor LCA `w` mapped from
left to `P`, counted by their sets of species, is `QI_pro(P, M_w)`. -/
theorem lemma2 (hG : G.IsTagged) {w : Finset (Fin G.m)} (hw : w ∈ G.internal)
    (hs : G.spec w = true) {P₁ P₂ P₃ : Finset X} (hP : IsTripartition P₁ P₂ P₃) :
    (#((univ.filter (G.MapsLeft w {P₁, P₂, P₃})).image G.species) : ℝ) =
      G.qiProNode P₁ P₂ P₃ w := by
  sorry

end GeneTree

end AstralPro
