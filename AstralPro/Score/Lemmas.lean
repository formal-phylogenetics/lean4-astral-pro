module

public import AstralPro.Score.Quartets
public import Astral.Approach.Tripartitions

/-!
# Lemmas 2, 3 and 4: the weights `w_pro` add up to the per-locus quartet score

Zhang et al. 2020, "Weight Calculation". Lemma 2 counts the SQ classes anchored at a speciation node
`w` and mapped from left to a tripartition `P` (formula (3)); Lemma 3 says that a matching SQ is
mapped from left to exactly one node of the species tree; Lemma 4 sums them up:
`q(S, 𝒢) = Σ_{P ∈ P(S)} w_pro(P)`.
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

/-- **Lemma 3** (`lemma3`). An SQ `Q` whose topology matches the binary species tree `T` is mapped
from left, `Q →^{w_G(Q)} P`, to exactly one node `P` of `T`. -/
theorem lemma3 (hG : G.IsTagged) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) (hM : G.Matches T Q) :
    ∃! P, P ∈ Astral.vertices T ∧ G.MapsLeft (G.anchorLCA Q) P Q := by
  sorry

/-- An SQ mapped from left to a node of a binary species tree matches it. -/
theorem matches_of_mapsLeft (hG : G.IsTagged) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {Q w : Finset (Fin G.m)} {P : Finset (Finset X)} (hP : P ∈ Astral.vertices T)
    (h : G.MapsLeft w P Q) : G.Matches T Q := by
  sorry

end GeneTree

/-- `w_pro` does not depend on the numbering of the parts of the tripartition. -/
theorem wPro_perm {k : ℕ} (𝒢 : Fin k → GeneTree X) (P : Fin 3 → Finset X)
    (σ : Equiv.Perm (Fin 3)) :
    wPro 𝒢 (P (σ 0)) (P (σ 1)) (P (σ 2)) = wPro 𝒢 (P 0) (P 1) (P 2) := by
  sorry

/-- On a node with three parts, `w_pro` of the node is `w_pro` of any numbering of its parts. -/
theorem wProNode_eq {k : ℕ} (𝒢 : Fin k → GeneTree X) {P₁ P₂ P₃ : Finset X} (h₁₂ : P₁ ≠ P₂)
    (h₁₃ : P₁ ≠ P₃) (h₂₃ : P₂ ≠ P₃) : wProNode 𝒢 {P₁, P₂, P₃} = wPro 𝒢 P₁ P₂ P₃ := by
  sorry

/-- **Lemma 4** (`lemma4`). The per-locus quartet score of a binary species tree `T` is the sum of
the weights `w_pro` of its nodes: `q(S, 𝒢) = Σ_{P ∈ P(S)} w_pro(P)`. -/
theorem lemma4 {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (plScore 𝒢 T : ℝ) = ∑ P ∈ Astral.vertices T, wProNode 𝒢 P := by
  sorry

end AstralPro
