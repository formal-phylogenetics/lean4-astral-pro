module

public import AstralPro.Algorithm.SearchSpace
public import AstralPro.External.ZhangEtAl2018.PartitionBound
public import Astral.Approach.RunningTime

/-!
# Claim 3: the running time of ASTRAL-Pro

Zhang et al. 2020, Claim 3 and its sketch of proof: "the running time of ASTRAL-Pro is
`O(D|X|^1.73) = O(D(nN)^1.73)`, where `N = Σ_G |ℒ_G|` and `D` denotes the number of unique gene tree
tripartitions tagged as speciations". By counting each unique gene tree tripartition once against each
species tree tripartition, the dynamic program computes `w_pro` of each allowed tripartition with `D`
evaluations of `QI_pro` (`wPro_eq_sum_unique`); the allowed tripartitions are the triples
`(A₁, A₂, A)` of clusters of `X* ∪ {S}` with `A = A₁ ⊎ A₂`, at most `|X* ∪ {S}|^{3/p}` by Kane and
Tao's bound, as in ASTRAL-III's analysis (a hypothesis until lean4-astral-iii is published).

## Conventions

There is no machine model, as in ASTRAL's formalization: the count `proOperations` charges one
evaluation of `QI_pro` for each pair of an allowed tripartition and a unique speciation tripartition.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The tripartition `M_w = (α(w₁)|α(w₂)|M₃)` of a node `w` of `G`. -/
def GeneTree.tripartitionAt (G : GeneTree X) (w : Finset (Fin G.m)) : Finset X × Finset X × Finset X :=
  (G.species (G.left w), G.species (G.right w), G.outerSpecies w)

/-- The unique gene tree tripartitions tagged as speciations, over all the gene trees; `D` is their
number. -/
def speciationTripartitions {k : ℕ} (𝒢 : Fin k → GeneTree X) :
    Finset (Finset X × Finset X × Finset X) :=
  univ.biUnion fun i => ((𝒢 i).internal.filter fun w => (𝒢 i).spec w = true).image
    (𝒢 i).tripartitionAt

/-- The number of speciation nodes with the tripartition `M`. -/
def multiplicity {k : ℕ} (𝒢 : Fin k → GeneTree X) (M : Finset X × Finset X × Finset X) : ℕ :=
  ∑ i, #(((𝒢 i).internal.filter fun w => (𝒢 i).spec w = true).filter fun w =>
    (𝒢 i).tripartitionAt w = M)

/-- **Counting each unique tripartition once** (`claim3:unique`). `w_pro(P)` is the sum over the unique
speciation tripartitions `M`, each with its number of nodes, of `QI_pro(P, M)`. -/
theorem wPro_eq_sum_unique {k : ℕ} (𝒢 : Fin k → GeneTree X) (P₁ P₂ P₃ : Finset X) :
    wPro 𝒢 P₁ P₂ P₃ = ∑ M ∈ speciationTripartitions 𝒢,
      (multiplicity 𝒢 M : ℝ) * qiPro P₁ P₂ P₃ M.1 M.2.1 M.2.2 := by
  sorry

/-- The operations of the dynamic program of ASTRAL-Pro with the allowed clusters `𝒞 = X*`: one
evaluation of `QI_pro` for each allowed tripartition and each unique speciation tripartition. -/
def proOperations {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒞 : Finset (Finset X)) : ℕ :=
  #(Astral.allowedTripartitions 𝒞) * #(speciationTripartitions 𝒢)

/-- **`D = O(N)`** (`claim3:D`). There are at most as many unique speciation tripartitions as genes. -/
theorem card_speciationTripartitions_le {k : ℕ} (𝒢 : Fin k → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) : #(speciationTripartitions 𝒢) ≤ ∑ i, (𝒢 i).m := by
  sorry

/-- **Claim 3** (`claim3`). Under Kane and Tao's bound, the dynamic program of ASTRAL-Pro with a set
`𝒳` of bipartitions takes at most `D · (2|X| + 1)^1.73` operations, `O(D|X|^1.73)`. -/
theorem claim3 (hKT : External.ZhangEtAl2018.PartitionBound) {k : ℕ} (𝒢 : Fin k → GeneTree X)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, Astral.IsBipartition b) :
    (proOperations 𝒢 (Astral.sides 𝒳) : ℝ) ≤
      #(speciationTripartitions 𝒢) * ((2 * #𝒳 + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) := by
  sorry

/-- **Claim 3 with Algorithm 2** (`claim3:poly`). With `X` built by Algorithm 2, of size
`O(nN)` when ASTRAL-III's methods give `O(nN)` bipartitions, the running time is `O(D(nN)^1.73)`:
polynomial in the number of species and of genes. -/
theorem claim3_buildX (hKT : External.ZhangEtAl2018.PartitionBound) {k : ℕ}
    (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged) (𝒳₃ : Finset (Finset (Finset X)))
    (h𝒳₃ : ∀ b ∈ 𝒳₃, Astral.IsBipartition b) (complete : Finset (Finset X) → Finset (Finset X))
    (hc : ∀ t, IsBinaryHierarchy (complete t)) :
    (proOperations 𝒢 (Astral.sides (buildX 𝒢 𝒳₃ complete)) : ℝ) ≤
      (∑ i, (𝒢 i).m : ℕ) *
        ((2 * (#𝒳₃ + 2 * Fintype.card X * ∑ i, (𝒢 i).m) + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) := by
  sorry

end AstralPro
