module

public import Mathlib

/-! # ASTRAL-Pro (Zhang et al. 2020): the statements of record

C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: Quartet-Based Species-Tree Inference
despite Paralogy*, Mol. Biol. Evol. 37(11) (2020), 3292–3307,
<https://doi.org/10.1093/molbev/msaa139>, with its Supplementary Material.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`AstralProChallenge`: Proposition 1 (equivalent SQs have one tree on species), Lemma 4 (the per-locus
quartet score is the sum of the weights `w_pro` of the nodes of the species tree), Lemma 2 (formula
(3), the count of the SQ classes at a speciation node mapped from left to a tripartition), Theorem 1
(ASTRAL's dynamic program with `w_pro` solves the MLQST problem), Claim 1 (rerooting along
speciations keeps the score), Proposition 3 and Theorem 2 (statistical consistency under the GDL
model of gene duplication and loss). Compared theorems tie the definitions to known values: the GDL
law is a probability distribution, the probability of no event, samples exist, and the score of the
gene tree of Figure 1 is `8`.

This module imports only Lean and Mathlib. The definitions between the markers are copied from
`AstralPro/Defs.lean` by `scripts/sync_challenge_defs.py`. -/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AstralProChallenge

open Finset MeasureTheory

section Trees

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H`
strictly contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- A rooted binary tree on the leaves `X`, given by its clusters: a hierarchy in which every
cluster with at least two leaves is the union of two disjoint clusters. -/
def IsBinaryHierarchy (G : Finset (Finset X)) : Prop :=
  IsHierarchy G ∧ ∀ A ∈ G, 2 ≤ #A → ∃ B ∈ G, ∃ C ∈ G, Disjoint B C ∧ B ∪ C = A

/-- The smallest cluster of `H` containing `T`: the intersection of the clusters of `H` that
contain `T`. -/
def lca (H : Finset (Finset X)) (T : Finset X) : Finset X :=
  (H.filter (T ⊆ ·)).inf id

/-- The unrooted tree of a rooted tree `G`: the sides of the splits induced by its non-root
clusters. -/
def unroot (G : Finset (Finset X)) : Finset (Finset X) :=
  G.erase univ ∪ (G.erase univ).image compl

/-- A binary unrooted tree: it has a binary rooting, in which every cluster with at least two taxa
has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- An unrooted tree, given by the sides of its splits. -/
def IsUnrootedTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T

/-- `P` is the partition of the taxa at a node of degree at least three of the unrooted tree `T`:
its blocks are sides of `T`, pairwise disjoint, cover `X`, number at least three, and every side of
`T` lies in a block or has its complement in one. -/
structure IsVertexPartition (T P : Finset (Finset X)) : Prop where
  mem : ∀ B ∈ P, B ∈ T
  pairwiseDisjoint : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
  cover : P.sup id = univ
  three_le : 3 ≤ P.card
  edge_in_block : ∀ C ∈ T, (∃ B ∈ P, C ⊆ B) ∨ ∃ B ∈ P, Cᶜ ⊆ B

open scoped Classical in
/-- The nodes of degree at least three of the tree `T`, as the partitions of the taxa that they
induce. -/
def vertices (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.filter fun P => IsVertexPartition T P

/-- The ways to number the parts of a node `P`: the triples of distinct blocks of `P`. -/
def orderings (P : Finset (Finset X)) : Finset (Finset X × Finset X × Finset X) :=
  (P ×ˢ P ×ˢ P).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- The bipartition `(A | S - A)` with side `A`: the unordered pair of its two sides. -/
def bipartition (A : Finset X) : Finset (Finset X) := {A, Aᶜ}

/-- A bipartition of the species: the pair of the two sides of a split, both nonempty. -/
def IsBipartition (b : Finset (Finset X)) : Prop :=
  ∃ A : Finset X, A.Nonempty ∧ Aᶜ.Nonempty ∧ b = bipartition A

/-- `X*`, the sets that are a side of a bipartition of `𝒳`. -/
def sides (𝒳 : Finset (Finset (Finset X))) : Finset (Finset X) := 𝒳.biUnion id

/-- The tree `T` draws its bipartitions from `𝒳`. -/
def DrawsFrom (T : Finset (Finset X)) (𝒳 : Finset (Finset (Finset X))) : Prop :=
  ∀ A ∈ T, bipartition A ∈ 𝒳

/-- All bipartitions of the species. -/
def allBipartitions : Finset (Finset (Finset X)) :=
  (univ.filter fun A : Finset X => A.Nonempty ∧ Aᶜ.Nonempty).image bipartition

end Trees

/-! ### Tagged gene trees and the per-locus quartet score -/

/-- A rooted binary gene tree with its leaves labelled by species, oriented and tagged. The genes
are `Fin m`. -/
structure GeneTree (X : Type*) where
  /-- The number of genes `m_G`. -/
  m : ℕ
  /-- The clusters: the sets of genes below the nodes of the tree. -/
  clusters : Finset (Finset (Fin m))
  /-- `α_G`: the species in which each gene is sampled. -/
  label : Fin m → X
  /-- The left child of each internal node, as given in the input. -/
  left : Finset (Fin m) → Finset (Fin m)
  /-- The tags of the internal nodes: `true` for a speciation, `false` for a duplication. -/
  spec : Finset (Fin m) → Bool

namespace GeneTree

variable {X : Type*} [DecidableEq X] (G : GeneTree X)

/-- The right child of the internal node `U`. -/
def right (U : Finset (Fin G.m)) : Finset (Fin G.m) := U \ G.left U

/-- `α_G(A)`: the species of the genes in `A`. -/
def species (A : Finset (Fin G.m)) : Finset X := A.image G.label

/-- Definition 1 (tagged trees): `G` is a rooted binary tree, the left child of each internal node is
one of its two children, and an internal node is tagged as a speciation only if the species below
its two children are disjoint. -/
structure IsTagged : Prop where
  binary : IsBinaryHierarchy G.clusters
  left_mem : ∀ U ∈ G.clusters, 2 ≤ #U → G.left U ∈ childClusters G.clusters U
  disjoint_of_spec : ∀ U ∈ G.clusters, 2 ≤ #U → G.spec U = true →
    Disjoint (G.species (G.left U)) (G.species (G.right U))

/-- `U` is an anchor of the quartet `Q` on `G`: both its children meet `Q`, and `Q` is not below
`U`. -/
def IsAnchor (Q U : Finset (Fin G.m)) : Prop :=
  U ∈ G.clusters ∧ 2 ≤ #U ∧ (∀ C ∈ childClusters G.clusters U, (C ∩ Q).Nonempty) ∧ ¬ Q ⊆ U

instance (Q U : Finset (Fin G.m)) : Decidable (G.IsAnchor Q U) := by
  unfold IsAnchor; infer_instance

/-- The anchors of the quartet `Q` on `G`. -/
def anchors (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  G.clusters.filter fun U => G.IsAnchor Q U

/-- Definition 3: the anchor LCA `ψ_G(Q)`, the smallest cluster containing both anchors. -/
def anchorLCA (Q : Finset (Fin G.m)) : Finset (Fin G.m) :=
  lca G.clusters ((G.anchors Q).sup id)

/-- Definition 2 (SQs): the genes of `Q` are in four species and the least common ancestor of any
three of them is a speciation. -/
def IsSQ (Q : Finset (Fin G.m)) : Prop :=
  #Q = 4 ∧ #(G.species Q) = 4 ∧ ∀ T ⊆ Q, #T = 3 → G.spec (lca G.clusters T) = true

instance (Q : Finset (Fin G.m)) : Decidable (G.IsSQ Q) := by
  unfold IsSQ; infer_instance

/-- `Σ_G`: the SQs of `G`. -/
def sqs : Finset (Finset (Fin G.m)) :=
  (univ.powersetCard 4).filter G.IsSQ

/-- Definition 4: two SQs are equivalent when they are on the same four species and have the same
anchor LCA. -/
def Equivalent (Q₁ Q₂ : Finset (Fin G.m)) : Prop :=
  G.species Q₁ = G.species Q₂ ∧ G.anchorLCA Q₁ = G.anchorLCA Q₂

/-- `Ω(G|Q)` as a rooted tree on species, by its clusters. -/
def speciesClusters (Q : Finset (Fin G.m)) : Finset (Finset X) :=
  (G.clusters.filter fun C => (C ∩ Q).Nonempty).image fun C => G.species (C ∩ Q)

/-- The sides of the splits of the unrooted tree `Ω(G|Q)`, as sets of species. -/
def geneSides (Q : Finset (Fin G.m)) : Finset (Finset X) :=
  ((G.clusters.filter fun C => (C ∩ Q).Nonempty ∧ ¬ Q ⊆ C).image fun C => G.species (C ∩ Q)) ∪
    ((G.clusters.filter fun C => (C ∩ Q).Nonempty ∧ ¬ Q ⊆ C).image fun C => G.species (Q \ C))

/-- `I(G)`: the internal nodes of `G`. -/
def internal : Finset (Finset (Fin G.m)) :=
  G.clusters.filter fun U => 2 ≤ #U

/-- `M₃` of Lemma 2 for the node `w`: the species of the genes `z` outside `w` whose least common
ancestor with `w` is a speciation. -/
def outerSpecies (w : Finset (Fin G.m)) : Finset X :=
  G.species (univ.filter fun z => z ∉ w ∧ G.spec (lca G.clusters (insert z w)) = true)

end GeneTree

section Score

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sides of the splits of `S|s`: the traces on `s` of the sides of `T` that cut `s`. -/
def speciesSides (T : Finset (Finset X)) (s : Finset X) : Finset (Finset X) :=
  (T.filter fun A => (A ∩ s).Nonempty ∧ (s \ A).Nonempty).image (· ∩ s)

/-- `Ω(G|Q) ≅ S|α_G(Q)`. -/
def GeneTree.Matches (G : GeneTree X) (T : Finset (Finset X)) (Q : Finset (Fin G.m)) : Prop :=
  G.geneSides Q = speciesSides T (G.species Q)

instance (G : GeneTree X) (T : Finset (Finset X)) (Q : Finset (Fin G.m)) :
    Decidable (G.Matches T Q) := by
  unfold GeneTree.Matches; infer_instance

/-- Definition 5: `q(S, G)`, the number of equivalence classes of SQs of `G` that match `T`. -/
def GeneTree.plScore (G : GeneTree X) (T : Finset (Finset X)) : ℕ :=
  #((G.sqs.filter (G.Matches T)).image fun Q => (G.species Q, G.anchorLCA Q))

/-- Definition 5: `q(S, 𝒢) = Σ_{G ∈ 𝒢} q(S, G)`. -/
def plScore {k : ℕ} (𝒢 : Fin k → GeneTree X) (T : Finset (Finset X)) : ℕ :=
  ∑ i, (𝒢 i).plScore T

/-- Definition 6 (the MLQST problem): `T` is a binary tree with the largest per-locus quartet score
among binary trees. The problem is read over binary trees, as the dynamic program returns them; an
unrooted tree scores at most as much as each of its binary refinements. -/
structure IsMLQSTOptimal {k : ℕ} (𝒢 : Fin k → GeneTree X) (T : Finset (Finset X)) : Prop where
  isBinaryTree : IsBinaryTree T
  le : ∀ T', IsBinaryTree T' → plScore 𝒢 T' ≤ plScore 𝒢 T

/-- The tripartition (or any set of parts) `P` can anchor a quartet with species `s`: every part
meets `s`. -/
def CanAnchor (P : Finset (Finset X)) (s : Finset X) : Prop :=
  ∀ B ∈ P, (B ∩ s).Nonempty

instance (P : Finset (Finset X)) (s : Finset X) : Decidable (CanAnchor P s) := by
  unfold CanAnchor; infer_instance

/-- The node `U` comes before the node `V` in a postorder traversal of `G`, with the orientation of
the input: `U` is below `V`, or `U` is in the left subtree and `V` in the right subtree of an internal
node. -/
def GeneTree.PostBefore (G : GeneTree X) (U V : Finset (Fin G.m)) : Prop :=
  U ⊂ V ∨ ∃ W ∈ G.clusters, 2 ≤ #W ∧ U ⊆ G.left W ∧ V ⊆ G.right W

instance (G : GeneTree X) (U V : Finset (Fin G.m)) : Decidable (G.PostBefore U V) := by
  unfold GeneTree.PostBefore; infer_instance

/-- Definition 7 (`Q →^w P`): `Q` is an SQ with anchor LCA `w`, `P` can anchor `Q`, and the two genes
of `Q` below the anchor of `Q` that comes first in a postorder traversal have their species in one
part of `P`. -/
def GeneTree.MapsLeft (G : GeneTree X) (w : Finset (Fin G.m)) (P : Finset (Finset X))
    (Q : Finset (Fin G.m)) : Prop :=
  G.IsSQ Q ∧ G.anchorLCA Q = w ∧ CanAnchor P (G.species Q) ∧
    ∃ u ∈ G.anchors Q, (∀ v ∈ G.anchors Q, v ≠ u → G.PostBefore u v) ∧
      ∃ B ∈ P, G.species (Q ∩ u) ⊆ B

instance (G : GeneTree X) (w : Finset (Fin G.m)) (P : Finset (Finset X)) (Q : Finset (Fin G.m)) :
    Decidable (G.MapsLeft w P Q) := by
  unfold GeneTree.MapsLeft; infer_instance

/-- The species sets `α_G(Q)` of the quartets `Q` with `Q →^w P`. -/
def GeneTree.mappedSpecies (G : GeneTree X) (w : Finset (Fin G.m)) (P : Finset (Finset X)) :
    Finset (Finset X) :=
  (univ.filter (G.MapsLeft w P)).image G.species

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

/-- Formula (3): `QI_pro(P, M)`, with `I_ij = |M_i ∩ P_j|`. -/
def qiPro (P₁ P₂ P₃ M₁ M₂ M₃ : Finset X) : ℝ :=
  let P : Fin 3 → Finset X := ![P₁, P₂, P₃]
  let M : Fin 3 → Finset X := ![M₁, M₂, M₃]
  let I : Fin 3 → Fin 3 → ℝ := fun i j => (#(M i ∩ P j) : ℝ)
  (∑ σ : Equiv.Perm (Fin 3), if σ 1 < σ 2 then
      ((#(M 0 ∩ P (σ 0))).choose 2 : ℝ) * I 1 (σ 1) * I 1 (σ 2) else 0) +
    ∑ σ : Equiv.Perm (Fin 3),
      I 0 (σ 0) * I 1 (σ 1) * I 2 (σ 2) * (I 0 (σ 0) + I 1 (σ 1) - 2) / 2

/-- `QI_pro(P, M_w)` for the node `w` of `G`. -/
def GeneTree.qiProNode (G : GeneTree X) (P₁ P₂ P₃ : Finset X) (w : Finset (Fin G.m)) : ℝ :=
  qiPro P₁ P₂ P₃ (G.species (G.left w)) (G.species (G.right w)) (G.outerSpecies w)

/-- Lemma 4's weight: `w_pro(P) = Σ_{G ∈ 𝒢} Σ_{w ∈ I(G)} QI_pro(P, M_w) · 1_spec(w)`. -/
def wPro {k : ℕ} (𝒢 : Fin k → GeneTree X) (P₁ P₂ P₃ : Finset X) : ℝ :=
  ∑ i, ∑ w ∈ (𝒢 i).internal, (𝒢 i).qiProNode P₁ P₂ P₃ w * if (𝒢 i).spec w then 1 else 0

/-- `w_pro` of a node of an unrooted tree, given by its set of parts: on a node with three parts,
the average over the six ways to number them. -/
def wProNode {k : ℕ} (𝒢 : Fin k → GeneTree X) (P : Finset (Finset X)) : ℝ :=
  (∑ t ∈ orderings P, wPro 𝒢 t.1 t.2.1 t.2.2) / 6

end Score

/-! ### ASTRAL's dynamic program with the weight `w_pro` -/

section DynamicProgram

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The allowed splits of `C`: the nonempty `A' ⊂ C` with `A' ∈ X*` and `C - A' ∈ X*`. -/
def astralSplits (𝒞 : Finset (Finset X)) (C : Finset X) : Finset (Finset X) :=
  𝒞.filter fun A => A.Nonempty ∧ A ⊂ C ∧ C \ A ∈ 𝒞

omit [Fintype X] in
theorem card_lt_of_mem_astralSplits {𝒞 : Finset (Finset X)} {C A : Finset X}
    (h : A ∈ astralSplits 𝒞 C) : A.card < C.card :=
  card_lt_card (mem_filter.1 h).2.2.1

omit [Fintype X] in
theorem card_sdiff_lt_of_mem_astralSplits {𝒞 : Finset (Finset X)} {C A : Finset X}
    (h : A ∈ astralSplits 𝒞 C) : (C \ A).card < C.card := by
  obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
  exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The recursion (2) with the weight `W` of tripartitions:
`V(A) = max V(A') + V(A - A') + W(A' | A - A' | S - A)`, `V({a}) = 0`. -/
def dpValue (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    WithBot ℝ :=
  if C.card = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      dpValue W 𝒞 A.1 + dpValue W 𝒞 (C \ A.1) + ((W A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_astralSplits A.2
  · exact card_sdiff_lt_of_mem_astralSplits A.2

/-- The allowed splits of `C` that attain the maximum of the recursion. -/
def dpOptimalSplits (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X))
    (C : Finset X) : Finset (Finset X) :=
  (astralSplits 𝒞 C).filter fun A =>
    dpValue W 𝒞 C = dpValue W 𝒞 A + dpValue W 𝒞 (C \ A) + ((W A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties. -/
inductive IsDPTraceback (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X)) :
    Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsDPTraceback W 𝒞 {x} {{x}}
  | node {C A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ dpOptimalSplits W 𝒞 C)
      (h₁ : IsDPTraceback W 𝒞 A R₁) (h₂ : IsDPTraceback W 𝒞 (C \ A) R₂) :
      IsDPTraceback W 𝒞 C (insert C (R₁ ∪ R₂))

/-- An output of ASTRAL-Pro on `𝒢` with the bipartitions `𝒳`. -/
def IsProOutput {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  ∃ R, IsDPTraceback (wPro 𝒢) (sides 𝒳) univ R ∧ T = unroot R

/-- ASTRAL-Pro returns `T`, whatever the rule for breaking ties. -/
def ProReturns {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  (∃ T', IsProOutput 𝒢 𝒳 T') ∧ ∀ T', IsProOutput 𝒢 𝒳 T' → T' = T

end DynamicProgram

/-! ### Rerooting -/

section Rerooting

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The partition of the leaves at the node `U` of a rooted tree `H`. -/
def nodePartition {L : Type*} [Fintype L] [DecidableEq L] (H : Finset (Finset L)) (U : Finset L) :
    Finset (Finset L) :=
  if U = univ then childClusters H U else insert Uᶜ (childClusters H U)

/-- The clusters of `H` rerooted on the branch above its cluster `C`. -/
def rerootClusters {L : Type*} [Fintype L] [DecidableEq L] (H : Finset (Finset L)) (C : Finset L) :
    Finset (Finset L) :=
  insert univ ((unroot H).filter fun D => D ⊆ C ∨ D ⊆ Cᶜ)

/-- `G` rerooted on the branch above its cluster `C`: each node keeps its tag, the new root is a
speciation. -/
def GeneTree.reroot (G : GeneTree X) (C : Finset (Fin G.m)) : GeneTree X where
  m := G.m
  clusters := rerootClusters G.clusters C
  label := G.label
  left U := if U = univ then C else
    if h : (childClusters (rerootClusters G.clusters C) U).Nonempty then h.choose else ∅
  spec U := if U = univ then true else
    decide (∃ V ∈ G.internal, V ≠ univ ∧
      nodePartition G.clusters V = nodePartition (rerootClusters G.clusters C) U ∧ G.spec V = true)

end Rerooting

/-! ### The GDL model -/

section GDL

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A rooted species tree: a hierarchy of clusters with a positive length on the edge above each
cluster other than the root. -/
structure SpeciesTree (X : Type*) [Fintype X] [DecidableEq X] where
  clusters : Finset (Finset X)
  univ_mem : (univ : Finset X) ∈ clusters
  singleton_mem : ∀ x : X, {x} ∈ clusters
  nonempty_of_mem : ∀ A ∈ clusters, A.Nonempty
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  length : Finset X → ℝ
  length_pos : ∀ A ∈ clusters, A ≠ univ → 0 < length A

/-- A species tree is binary if every cluster with at least two taxa is the union of two disjoint
clusters. -/
def SpeciesTree.IsBinary (σ : SpeciesTree X) : Prop :=
  ∀ A ∈ σ.clusters, 2 ≤ #A → ∃ B ∈ σ.clusters, ∃ C ∈ σ.clusters, Disjoint B C ∧ B ∪ C = A

/-- The parameters of the GDL model: a rooted binary species tree with an orientation, the length
of the edge above its root, and the duplication and loss rates. -/
structure GDLModel (X : Type*) [Fintype X] [DecidableEq X] where
  σ : SpeciesTree X
  binary : σ.IsBinary
  left : Finset X → Finset X
  left_mem : ∀ A ∈ σ.clusters, 2 ≤ #A → left A ∈ childClusters σ.clusters A
  top : ℝ
  top_nonneg : 0 ≤ top
  dupRate : ℝ
  lossRate : ℝ
  dupRate_nonneg : 0 ≤ dupRate
  lossRate_nonneg : 0 ≤ lossRate

/-- What happens to a lineage entering an edge of the species tree. -/
inductive History where
  | loss : History
  | dup (h₁ h₂ : History) : History
  | spec (h₁ h₂ : History) : History
  | leaf : History
  deriving DecidableEq

namespace GDLModel

variable (M : GDLModel X)

/-- The length of the edge above the cluster `A`. -/
def edge (A : Finset X) : ℝ := if A = univ then M.top else M.σ.length A

/-- The right child of an internal node of the species tree. -/
def right (A : Finset X) : Finset X := A \ M.left A

/-- The probability that a lineage at time `t` before the lower end of the edge above `A` has the
history `h`. -/
def edgeProb : Finset X → ℝ → History → ℝ
  | _, t, .loss =>
      ∫ s in (0)..t, M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s)
  | A, t, .dup h₁ h₂ =>
      ∫ s in (0)..t, M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s) *
        (edgeProb A (t - s) h₁ * edgeProb A (t - s) h₂)
  | A, t, .spec h₁ h₂ =>
      if 2 ≤ #A then
        Real.exp (-(M.dupRate + M.lossRate) * t) *
          (edgeProb (M.left A) (M.edge (M.left A)) h₁ * edgeProb (M.right A) (M.edge (M.right A)) h₂)
      else 0
  | A, t, .leaf => if #A = 1 then Real.exp (-(M.dupRate + M.lossRate) * t) else 0

/-- The law of the history of the gene family. -/
def law (h : History) : ℝ := M.edgeProb univ M.top h

/-- The species of the surviving genes, from left to right. -/
def genes : Finset X → History → List X
  | _, .loss => []
  | A, .dup h₁ h₂ => genes A h₁ ++ genes A h₂
  | A, .spec h₁ h₂ => genes (M.left A) h₁ ++ genes (M.right A) h₂
  | A, .leaf => A.toList

/-- The family survives: it has at least one gene. -/
def Survives (h : History) : Prop := M.genes univ h ≠ []

instance (h : History) : Decidable (M.Survives h) := by
  unfold Survives; infer_instance

/-- The probability that the family survives. -/
def survival : ℝ := ∑' h, if M.Survives h then M.law h else 0

/-- The law of the history conditioned on survival. -/
def condLaw (h : History) : ℝ := if M.Survives h then M.law h / M.survival else 0

/-- The internal nodes of the observed gene tree below a lineage entering the edge above `A`: for each
event with surviving genes on both sides, the positions of its genes, whether it is a speciation,
and the positions of its left side. -/
def events : Finset X → ℕ → History → List (Finset ℕ × Bool × Finset ℕ)
  | _, _, .loss => []
  | _, _, .leaf => []
  | A, o, .dup h₁ h₂ =>
      let n₁ := (M.genes A h₁).length
      let n₂ := (M.genes A h₂).length
      (if 0 < n₁ ∧ 0 < n₂ then [(Finset.range (n₁ + n₂) |>.map (addLeftEmbedding o), false,
        Finset.range n₁ |>.map (addLeftEmbedding o))] else []) ++
        events A o h₁ ++ events A (o + n₁) h₂
  | A, o, .spec h₁ h₂ =>
      let n₁ := (M.genes (M.left A) h₁).length
      let n₂ := (M.genes (M.right A) h₂).length
      (if 0 < n₁ ∧ 0 < n₂ then [(Finset.range (n₁ + n₂) |>.map (addLeftEmbedding o), true,
        Finset.range n₁ |>.map (addLeftEmbedding o))] else []) ++
        events (M.left A) o h₁ ++ events (M.right A) (o + n₁) h₂

/-- The genes among the first `m` positions with positions in `S`. -/
def toFin (m : ℕ) (S : Finset ℕ) : Finset (Fin m) := univ.filter fun i => (i : ℕ) ∈ S

/-- The observed gene tree of the history `h`, correctly rooted and tagged. -/
def observed (h : History) : GeneTree X where
  m := (M.genes univ h).length
  clusters := insert univ ((univ.image fun i => {i}) ∪
    ((M.events univ 0 h).map fun e => toFin _ e.1).toFinset)
  label i := (M.genes univ h).get i
  left U := match (M.events univ 0 h).find? (fun e => decide (toFin _ e.1 = U)) with
    | some e => toFin _ e.2.2
    | none => ∅
  spec U := (M.events univ 0 h).any fun e => decide (toFin _ e.1 = U) && e.2.1

/-- The history of a lineage entering the edge above `A` with no duplication and no loss. -/
def quiet (A : Finset X) : History :=
  if 2 ≤ #A ∧ #(M.left A) < #A ∧ #(M.right A) < #A then
    .spec (quiet (M.left A)) (quiet (M.right A))
  else .leaf
termination_by #A
decreasing_by all_goals omega

end GDLModel

/-- A sequence of independent histories of gene families, each with the law of the GDL model
conditioned on survival. -/
structure IsGDLSample (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Ω → History) : Prop where
  measurable : ∀ i h, MeasurableSet (H i ⁻¹' {h})
  indep : ∀ (s : Finset ℕ) (g : ℕ → History),
    P (⋂ i ∈ s, H i ⁻¹' {g i}) = ∏ i ∈ s, P (H i ⁻¹' {g i})
  law : ∀ i h, P.real (H i ⁻¹' {h}) = M.condLaw h

/-- The input of the method after `k` gene families: their observed gene trees. -/
def gdlGeneTrees (M : GDLModel X) {Ω : Type*} (H : ℕ → Ω → History) (k : ℕ) (ω : Ω) :
    Fin k → GeneTree X :=
  fun i => M.observed (H i ω)

end GDL

/-! ### The example of Figure 1 -/

namespace Figure1

/-- The clusters of the gene tree of Figure 1, its genes numbered
`sbay2, spar2, smik2, scer2, sbay1, smik1, spar1, scer1, scas1, scas2 = 0, …, 9`. -/
def clusters : Finset (Finset (Fin 10)) :=
  {univ, {0, 1, 2, 3, 4, 5, 6, 7}, {0, 1, 2, 3}, {1, 2, 3}, {2, 3}, {4, 5, 6, 7}, {5, 6, 7}, {6, 7},
    {8, 9}, {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}}

/-- The left children of the gene tree of Figure 1. -/
def left (U : Finset (Fin 10)) : Finset (Fin 10) :=
  if U = univ then {0, 1, 2, 3, 4, 5, 6, 7} else if U = {0, 1, 2, 3, 4, 5, 6, 7} then {0, 1, 2, 3}
  else if U = {0, 1, 2, 3} then {0} else if U = {1, 2, 3} then {1} else if U = {2, 3} then {2}
  else if U = {4, 5, 6, 7} then {4} else if U = {5, 6, 7} then {5} else if U = {6, 7} then {6}
  else if U = {8, 9} then {8} else ∅

/-- The gene tree of Figure 1, on the species `scas, sbay, smik, spar, scer = 0, …, 4`: the nodes
`{0, …, 7}` and `{8, 9}` are duplications, the others speciations. -/
abbrev geneTree : GeneTree (Fin 5) where
  m := 10
  clusters := clusters
  label := ![1, 3, 2, 4, 1, 2, 3, 4, 0, 0]
  left := left
  spec U := !(decide (U = {0, 1, 2, 3, 4, 5, 6, 7}) || decide (U = {8, 9}))

/-- The species tree `(scas, (sbay, (smik, (spar, scer))))` of Figure 1, by the sides of its
splits. -/
def speciesTree : Finset (Finset (Fin 5)) :=
  unroot {univ, {1, 2, 3, 4}, {2, 3, 4}, {3, 4}, {0}, {1}, {2}, {3}, {4}}

end Figure1

end AstralProChallenge
-- END SHARED DEFINITIONS

namespace AstralProChallenge

open Finset MeasureTheory Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Proposition 1.** Equivalent SQs `Q₁`, `Q₂` of a tagged tree have the same rooted tree on
species: `Ω(G|Q₁) ≅ Ω(G|Q₂)`. -/
theorem prop1 {G : GeneTree X} (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁)
    (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) : G.speciesClusters Q₁ = G.speciesClusters Q₂ := by
  sorry

/-- **Lemma 2 (formula (3)).** For a speciation node `w` of a tagged tree, with left child `w₁` and
right child `w₂`, and a tripartition `P` of the species, the number of species sets `α_G(Q)` of the
quartets `Q` with `Q →^w P` is `QI_pro(P, M_w)`, with `M_w = (α_G(w₁)|α_G(w₂)|M₃)`. -/
theorem lemma2 {G : GeneTree X} (hG : G.IsTagged) {w : Finset (Fin G.m)} (hw : w ∈ G.internal)
    (hs : G.spec w = true) {P₁ P₂ P₃ : Finset X} (hP : IsTripartition P₁ P₂ P₃) :
    (#(G.mappedSpecies w {P₁, P₂, P₃}) : ℝ) = G.qiProNode P₁ P₂ P₃ w := by
  sorry

/-- **Lemma 4.** The per-locus quartet score of a binary species tree is the sum of the weights
`w_pro` of its nodes: `q(S, 𝒢) = Σ_{P ∈ P(S)} w_pro(P)`. -/
theorem lemma4 {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (plScore 𝒢 T : ℝ) = ∑ P ∈ vertices T, wProNode 𝒢 P := by
  sorry

/-- **Theorem 1.** With all the bipartitions of the species, ASTRAL-Pro returns a tree, and every tree
it can return, whatever the rule for breaking ties, is an optimal solution of the MLQST problem. -/
theorem theorem1 [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged) :
    (∃ T, IsProOutput 𝒢 allBipartitions T) ∧
      ∀ T, IsProOutput 𝒢 allBipartitions T → IsMLQSTOptimal 𝒢 T := by
  sorry

/-- **Theorem 1, over all trees.** A tree that ASTRAL-Pro returns with all bipartitions scores at
least as much as every unrooted tree on the species, binary or not. -/
theorem theorem1_all_trees [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) {T : Finset (Finset X)}
    (hT : IsProOutput 𝒢 allBipartitions T) {T' : Finset (Finset X)} (hT' : IsUnrootedTree T') :
    plScore 𝒢 T' ≤ plScore 𝒢 T := by
  sorry

/-- **Claim 1.** If all the nodes on the path between the root and the node `U` are tagged as
speciations, rerooting `G` on any branch of that path gives a tagged tree with the same per-locus
score with respect to every species tree. -/
theorem claim1 {G : GeneTree X} (hG : G.IsTagged) {U C : Finset (Fin G.m)} (hU : U ∈ G.clusters)
    (hpath : ∀ V ∈ G.internal, U ⊆ V → G.spec V = true) (hC : C ∈ G.clusters) (hUC : U ⊆ C)
    (hCu : C ≠ univ) :
    (G.reroot C).IsTagged ∧ ∀ T : Finset (Finset X), (G.reroot C).plScore T = G.plScore T := by
  sorry

/-- **Proposition 3.** Under the GDL model, every SQ of every correctly tagged and rooted gene tree
has the topology of the species tree. -/
theorem prop3 (M : GDLModel X) {h : History} (hh : M.condLaw h ≠ 0) :
    (M.observed h).IsTagged ∧
      ∀ Q ∈ (M.observed h).sqs, (M.observed h).Matches (unroot M.σ.clusters) Q := by
  sorry

/-- **Theorem 2.** Under the GDL model, the solution of the MLQST problem is a statistically
consistent estimator of the species tree for correctly rooted and tagged gene trees: the probability
that the unrooted species tree is the only optimal solution tends to `1`. -/
theorem theorem2 (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ∀ T, IsMLQSTOptimal (gdlGeneTrees M H k ω) T ↔
      T = unroot M.σ.clusters}) atTop (𝓝 1) := by
  sorry

/-- **Theorem 2, ASTRAL-Pro.** The probability that ASTRAL-Pro with all bipartitions returns the
unrooted species tree, whatever its rule for breaking ties, tends to `1`. -/
theorem theorem2_returns (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ProReturns (gdlGeneTrees M H k ω) allBipartitions
      (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- The GDL law conditioned on survival is a probability distribution. -/
theorem hasSum_condLaw (M : GDLModel X) : HasSum M.condLaw 1 := by
  sorry

/-- The probability of the history with no event is `e^{-(λ+μ) L}`, `L` the total length of the
species tree, edge above the root included. -/
theorem law_quiet (M : GDLModel X) :
    M.law (M.quiet univ) =
      Real.exp (-(M.dupRate + M.lossRate) * ∑ A ∈ M.σ.clusters, M.edge A) := by
  sorry

/-- Samples of gene families exist, so that Theorem 2 is not vacuous. -/
theorem exists_isGDLSample (M : GDLModel X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℕ → Ω → History), IsGDLSample M P H := by
  sorry

/-- **Figure 1.** The gene tree of Figure 1 is a tagged tree, the species tree is binary, the gene tree
has ten equivalence classes of SQs, and its per-locus quartet score is `8`. -/
theorem figure1 :
    Figure1.geneTree.IsTagged ∧ IsBinaryTree Figure1.speciesTree ∧
      #(Figure1.geneTree.sqs.image fun Q => (Figure1.geneTree.species Q,
        Figure1.geneTree.anchorLCA Q)) = 10 ∧
      Figure1.geneTree.plScore Figure1.speciesTree = 8 := by
  sorry

end AstralProChallenge
