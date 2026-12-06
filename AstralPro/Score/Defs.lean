module

public import Phylogenetics.Hierarchy.Basic
public import Phylogenetics.Tree.Splits
public import Astral.Approach.Weights
public import Mathlib.Data.Fintype.Perm
public import AstralPro.Defs

/-!
# Tagged gene trees, speciation-driven quartets and the per-locus quartet score

Zhang, Scornavacca, Molloy, Mirarab 2020, Materials and Methods, "Notations and Definitions" and
"Per-Locus Quartet Score" (Definitions 1 to 7), and the weights of "Weight Calculation" (Lemma 2's
`M_w` and `QI_pro`, Lemma 4's `w_pro`).

## Conventions

* The species form a finite type `X`. A gene tree `G` has the genes `Fin G.m` as leaves
  (`ℒ_G = {1, …, m_G}`), and `G.label = α_G` gives the species of each gene.
* A rooted tree is given by its set of clusters (`Phylogenetics.IsHierarchy`): the sets of genes
  below its nodes. Its internal nodes are its clusters with two genes or more. A gene tree is
  binary (`Phylogenetics.IsBinaryHierarchy`), and comes with the orientation of the input: the
  left child `G.left U` of each internal node `U`; the right child is `U \ G.left U`.
* The tags are `G.spec U = true` for a speciation, `false` for a duplication.
* A species tree is an unrooted binary tree on `X`, given by the sides of its splits
  (`Phylogenetics.IsBinaryTree`), as in ASTRAL's formalization (lean4-astral). Its nodes are its
  tripartitions, the partitions of `X` into the sides of the three edges at a node
  (`Astral.vertices`).
* `Ω(G|Q) ≅ S|α_G(Q)`: the unrooted tree that `G` induces on the quartet `Q`, with each gene
  replaced by its species, is the tree that the species tree induces on the species of `Q`. Both are
  given by the sides of their splits on `α_G(Q)` (`Matches`).
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

/-- A rooted binary gene tree with its leaves labelled by species, oriented and tagged (Zhang et
al. 2020, "Notations and Definitions", Definition 1): `m` genes `Fin m`, the clusters of the tree,
the species `label = α_G` of each gene, the left child of each internal node as given in the input,
and the tags (`true` for a speciation). The structure is the Challenge's; the properties that make it
a tagged tree are `GeneTree.IsTagged`. -/
abbrev GeneTree (X : Type*) := AstralProChallenge.GeneTree X

namespace GeneTree

variable {X : Type*} [DecidableEq X] (G : GeneTree X)

/-- The right child of the internal node `U`. -/
def right (U : Finset (Fin G.m)) : Finset (Fin G.m) := U \ G.left U

/-- `α_G(A)`: the species of the genes in `A`. -/
def species (A : Finset (Fin G.m)) : Finset X := A.image G.label

/-- **Definition 1** (`def1`, tagged trees). `G` is a rooted binary tree, the left child of each
internal node is one of its two children, and an internal node is tagged as a speciation only if
the species below its two children are disjoint. -/
structure IsTagged : Prop where
  binary : IsBinaryHierarchy G.clusters
  left_mem : ∀ U ∈ G.clusters, 2 ≤ #U → G.left U ∈ childClusters G.clusters U
  disjoint_of_spec : ∀ U ∈ G.clusters, 2 ≤ #U → G.spec U = true →
    Disjoint (G.species (G.left U)) (G.species (G.right U))

/-- `U` is an anchor of the quartet `Q` on `G`: a node of degree three in the subtree of `G`
spanned by `Q`. Both children of `U` meet `Q`, and `Q` is not below `U`. -/
def IsAnchor (Q U : Finset (Fin G.m)) : Prop :=
  U ∈ G.clusters ∧ 2 ≤ #U ∧ (∀ C ∈ childClusters G.clusters U, (C ∩ Q).Nonempty) ∧ ¬ Q ⊆ U

instance (Q U : Finset (Fin G.m)) : Decidable (G.IsAnchor Q U) := by
  unfold IsAnchor; infer_instance

/-- The anchors of the quartet `Q` on `G`. -/
def anchors (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  G.clusters.filter fun U => G.IsAnchor Q U

/-- **Definition 3** (`def3`, quartet anchor LCA). `ψ_G(Q)`: the least common ancestor of the two
anchors of `Q`, the smallest cluster containing both. -/
def anchorLCA (Q : Finset (Fin G.m)) : Finset (Fin G.m) :=
  lca G.clusters ((G.anchors Q).sup id)

/-- `Q ◁ G`: the quartet `Q` has the unbalanced topology on `G`, one anchor descending from the
other. Otherwise it has the balanced topology, `Q ⊥ G`. -/
def IsUnbalanced (Q : Finset (Fin G.m)) : Prop :=
  ∃ u ∈ G.anchors Q, ∃ v ∈ G.anchors Q, u ⊂ v

instance (Q : Finset (Fin G.m)) : Decidable (G.IsUnbalanced Q) := by
  unfold IsUnbalanced; infer_instance

/-- The least common ancestor of the genes `T`. -/
abbrev lcaOf (T : Finset (Fin G.m)) : Finset (Fin G.m) := lca G.clusters T

/-- **Definition 2** (`def2`, speciation-driven quartets, SQ). The genes of `Q` are in four
different species and the least common ancestor of any three of them is tagged as a speciation. -/
def IsSQ (Q : Finset (Fin G.m)) : Prop :=
  #Q = 4 ∧ #(G.species Q) = 4 ∧ ∀ T ⊆ Q, #T = 3 → G.spec (G.lcaOf T) = true

instance (Q : Finset (Fin G.m)) : Decidable (G.IsSQ Q) := by
  unfold IsSQ; infer_instance

/-- `Σ_G`: the speciation-driven quartets of `G`. -/
def sqs : Finset (Finset (Fin G.m)) :=
  (univ.powersetCard 4).filter G.IsSQ

/-- **Definition 4** (`def4`, equivalent SQs). Two SQs are equivalent when they are on the same four
species and have the same anchor LCA. -/
def Equivalent (Q₁ Q₂ : Finset (Fin G.m)) : Prop :=
  G.species Q₁ = G.species Q₂ ∧ G.anchorLCA Q₁ = G.anchorLCA Q₂

/-- `Ω(G|Q)` as a rooted tree on species: the clusters of `G` restricted to `Q`, each gene replaced
by its species. For a quartet on four species it is a rooted tree on those species, and two such
trees are isomorphic exactly when these sets are equal. -/
def speciesClusters (Q : Finset (Fin G.m)) : Finset (Finset X) :=
  (G.clusters.filter fun C => (C ∩ Q).Nonempty).image fun C => G.species (C ∩ Q)

/-- The sides of the splits of the unrooted tree `Ω(G|Q)`, as sets of species: the species of the
genes of `Q` below a node of `G` that does not hold all of `Q`, and the species of the other genes
of `Q`. -/
def geneSides (Q : Finset (Fin G.m)) : Finset (Finset X) :=
  ((G.clusters.filter fun C => (C ∩ Q).Nonempty ∧ ¬ Q ⊆ C).image fun C => G.species (C ∩ Q)) ∪
    ((G.clusters.filter fun C => (C ∩ Q).Nonempty ∧ ¬ Q ⊆ C).image fun C => G.species (Q \ C))

end GeneTree

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sides of the splits of `S|s`, the tree that the unrooted tree `T` induces on the species
`s`: the traces on `s` of the sides of `T` that cut `s`. -/
def speciesSides (T : Finset (Finset X)) (s : Finset X) : Finset (Finset X) :=
  (T.filter fun A => (A ∩ s).Nonempty ∧ (s \ A).Nonempty).image (· ∩ s)

namespace GeneTree

variable (G : GeneTree X)

/-- `Ω(G|Q) ≅ S|α_G(Q)`: the species tree `T` induces on the species of `Q` the unrooted tree that
`G` induces on `Q`, with genes replaced by species. -/
def Matches (T : Finset (Finset X)) (Q : Finset (Fin G.m)) : Prop :=
  G.geneSides Q = speciesSides T (G.species Q)

instance (T : Finset (Finset X)) (Q : Finset (Fin G.m)) : Decidable (G.Matches T Q) := by
  unfold Matches; infer_instance

/-- **Definition 5** (`def5:gene`, per-locus quartet score). `q(S, G)`: the number of equivalence classes
of SQs of `G` whose topology matches the species tree `T`, each class given by its pair of species
set and anchor LCA. -/
def plScore (T : Finset (Finset X)) : ℕ :=
  #((G.sqs.filter (G.Matches T)).image fun Q => (G.species Q, G.anchorLCA Q))

end GeneTree

/-- **Definition 5** (`def5`). The per-locus quartet score of the species tree `T` with respect to the
gene trees `𝒢`: `q(S, 𝒢) = Σ_{G ∈ 𝒢} q(S, G)`. -/
def plScore {k : ℕ} (𝒢 : Fin k → GeneTree X) (T : Finset (Finset X)) : ℕ :=
  ∑ i, (𝒢 i).plScore T

/-- **Definition 6** (`def6`, the MLQST problem). `T` is an optimal solution: a binary tree on the
species with the largest per-locus quartet score among binary trees. The problem is read over
binary trees, as the dynamic program returns them; an unrooted tree scores at most as much as each
of its binary refinements. -/
structure IsMLQSTOptimal {k : ℕ} (𝒢 : Fin k → GeneTree X) (T : Finset (Finset X)) : Prop where
  isBinaryTree : IsBinaryTree T
  le : ∀ T', IsBinaryTree T' → plScore 𝒢 T' ≤ plScore 𝒢 T

/-- The MLQST problem restricted to a set `𝒳` of bipartitions: `T` is a binary tree drawing its
bipartitions from `𝒳` with the largest per-locus quartet score among such trees. -/
structure IsMLQSTOptimalIn {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop where
  isBinaryTree : IsBinaryTree T
  drawsFrom : Astral.DrawsFrom T 𝒳
  le : ∀ T', IsBinaryTree T' → Astral.DrawsFrom T' 𝒳 → plScore 𝒢 T' ≤ plScore 𝒢 T

/-- The tripartition (or any set of parts) `P` can anchor a quartet with species `s`: every part
meets `s` ("`∀ i : P_i ∩ α_G(Q) ≠ ∅`"). -/
def CanAnchor (P : Finset (Finset X)) (s : Finset X) : Prop :=
  ∀ B ∈ P, (B ∩ s).Nonempty

instance (P : Finset (Finset X)) (s : Finset X) : Decidable (CanAnchor P s) := by
  unfold CanAnchor; infer_instance

namespace GeneTree

variable (G : GeneTree X)

/-- The node `U` comes before the node `V` in a postorder traversal of `G`, with the orientation of
the input: `U` is below `V`, or `U` is in the left subtree and `V` in the right subtree of an internal
node. -/
def PostBefore (U V : Finset (Fin G.m)) : Prop :=
  U ⊂ V ∨ ∃ W ∈ G.clusters, 2 ≤ #W ∧ U ⊆ G.left W ∧ V ⊆ G.right W

instance (U V : Finset (Fin G.m)) : Decidable (G.PostBefore U V) := by
  unfold PostBefore; infer_instance

/-- **Definition 7** (`def7`, `Q →^w P`). The quartet `Q` is an SQ with anchor LCA `w` and is mapped
from left to the tripartition `P`: `P` can anchor `Q`, and the two genes of `Q` below the anchor of
`Q` that comes first in a postorder traversal of `G` have their species in the same part of `P`. -/
def MapsLeft (w : Finset (Fin G.m)) (P : Finset (Finset X)) (Q : Finset (Fin G.m)) : Prop :=
  G.IsSQ Q ∧ G.anchorLCA Q = w ∧ CanAnchor P (G.species Q) ∧
    ∃ u ∈ G.anchors Q, (∀ v ∈ G.anchors Q, v ≠ u → G.PostBefore u v) ∧
      ∃ B ∈ P, G.species (Q ∩ u) ⊆ B

instance (w : Finset (Fin G.m)) (P : Finset (Finset X)) (Q : Finset (Fin G.m)) :
    Decidable (G.MapsLeft w P Q) := by
  unfold MapsLeft; infer_instance

/-- `M₃` of Lemma 2 for the node `w`: the species of the genes `z` outside `w` whose least common
ancestor with `w` is tagged as a speciation. -/
def outerSpecies (w : Finset (Fin G.m)) : Finset X :=
  G.species (univ.filter fun z => z ∉ w ∧ G.spec (G.lcaOf (insert z w)) = true)

end GeneTree

/-- **Equation (3)** (`eq3`). `QI_pro(P, M)` for the tripartitions `P = (P₁|P₂|P₃)` and
`M = (M₁|M₂|M₃)`, with `I_ij = |M_i ∩ P_j|`:
`Σ_{(i,j,k) ∈ B₃, j < k} C(I_1i, 2) I_2j I_2k + Σ_{(i,j,k) ∈ B₃} I_1i I_2j I_3k (I_1i + I_2j - 2) / 2`,
where `B₃` is the set of permutations of `{1, 2, 3}`. -/
noncomputable def qiPro (P₁ P₂ P₃ M₁ M₂ M₃ : Finset X) : ℝ :=
  let P : Fin 3 → Finset X := ![P₁, P₂, P₃]
  let M : Fin 3 → Finset X := ![M₁, M₂, M₃]
  let I : Fin 3 → Fin 3 → ℝ := fun i j => (#(M i ∩ P j) : ℝ)
  (∑ σ : Equiv.Perm (Fin 3), if σ 1 < σ 2 then
      ((#(M 0 ∩ P (σ 0))).choose 2 : ℝ) * I 1 (σ 1) * I 1 (σ 2) else 0) +
    ∑ σ : Equiv.Perm (Fin 3),
      I 0 (σ 0) * I 1 (σ 1) * I 2 (σ 2) * (I 0 (σ 0) + I 1 (σ 1) - 2) / 2

/-- `QI_pro(P, M_w)` for the node `w` of `G`: `M_w = (α_G(w₁)|α_G(w₂)|M₃)` with `w₁`, `w₂` the
left and right children of `w` (Lemma 2). -/
noncomputable def GeneTree.qiProNode (G : GeneTree X) (P₁ P₂ P₃ : Finset X)
    (w : Finset (Fin G.m)) : ℝ :=
  qiPro P₁ P₂ P₃ (G.species (G.left w)) (G.species (G.right w)) (G.outerSpecies w)

/-- `I(G)`: the internal nodes of `G`, its clusters with two genes or more. -/
def GeneTree.internal (G : GeneTree X) : Finset (Finset (Fin G.m)) :=
  G.clusters.filter fun U => 2 ≤ #U

/-- **The weight of Lemma 4.** `w_pro(P) = Σ_{G ∈ 𝒢} Σ_{w ∈ I(G)} QI_pro(P, M_w) · 1_spec(w)`
for the tripartition `P = (P₁|P₂|P₃)`. -/
noncomputable def wPro {k : ℕ} (𝒢 : Fin k → GeneTree X) (P₁ P₂ P₃ : Finset X) : ℝ :=
  ∑ i, ∑ w ∈ (𝒢 i).internal, (𝒢 i).qiProNode P₁ P₂ P₃ w * if (𝒢 i).spec w then 1 else 0

/-- `w_pro` of a node of an unrooted tree, given by its set of parts: on a node with three parts, the
average of `w_pro` over the six ways to number them. `w_pro` does not depend on the numbering
(`wPro_perm`), so on a tripartition it is `w_pro(P₁|P₂|P₃)` for any numbering. -/
noncomputable def wProNode {k : ℕ} (𝒢 : Fin k → GeneTree X) (P : Finset (Finset X)) : ℝ :=
  (∑ t ∈ Astral.orderings P, wPro 𝒢 t.1 t.2.1 t.2.2) / 6

end AstralPro
