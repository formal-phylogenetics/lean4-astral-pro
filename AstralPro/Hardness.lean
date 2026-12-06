module

public import AstralPro.Algorithm.Claim2
public import Astral.Approach.NPHard

/-!
# The MLQST problem is NP-hard

Zhang et al. 2020, "Statistical Consistency": "When the input set `𝒢` has only speciation nodes, the
MLQST problem reduces to the MQSST problem solved by ASTRAL. Thus, like the MQSST, the MLQST is
NP-hard (Lafond and Scornavacca 2019)."

The decision version, on instances given as data: the number `n` of species `0, …, n - 1`, the gene
trees, each the species of its genes, its clusters tagged as speciations and its clusters tagged as
duplications (each a list of genes), and a threshold. The clusters of a gene tree are the listed ones,
all its genes and the single genes. An instance belongs to the problem when its gene trees are tagged
trees (Definition 1) and some binary tree on the species has per-locus quartet score at least the
threshold (`mlqst`). Instances are encoded in binary (`encMLQST`). Polynomial time is that of
multi-tape Turing machines, and NP-hardness that of the CSLib frontier library, as for MQSST in
ASTRAL's formalization.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics Cslib Cslib.Complexity Turing.MultiTapeTM

/-- A gene tree of an instance: the species of its genes, its clusters tagged as speciations, its
clusters tagged as duplications. -/
abbrev GeneTreeData := List ℕ × List (List ℕ) × List (List ℕ)

/-- An instance of the decision version of MLQST: the number of species, the gene trees, the
threshold. -/
abbrev MLQSTInstance := ℕ × List GeneTreeData × ℕ

/-- The encoding of an instance, in binary. -/
def encMLQST : MLQSTInstance ↪ List Bool :=
  encProd encNat (encProd (encList (encProd (encList encNat)
    (encProd (encList (encList encNat)) (encList (encList encNat))))) encNat)

/-- The gene tree `G` on the species `Fin n` is the one that the data `g` describe: its genes have the
listed species, its clusters are the listed ones with all the genes and the single genes, and its
internal nodes tagged as speciations are the clusters listed as such. -/
def Encodes (n : ℕ) (g : GeneTreeData) (G : GeneTree (Fin n)) : Prop :=
  G.m = g.1.length ∧ (∀ j : Fin G.m, ((G.label j : Fin n) : ℕ) = g.1.getD j 0) ∧
    G.clusters = insert univ ((univ.image fun j => {j}) ∪
      ((g.2.1 ++ g.2.2).map fun c => univ.filter fun j : Fin G.m => (j : ℕ) ∈ c).toFinset) ∧
    ∀ U ∈ G.internal, G.spec U = true ↔ ∃ c ∈ g.2.1, U = univ.filter fun j : Fin G.m => (j : ℕ) ∈ c

/-- **MLQST, the decision version**: the gene trees of the instance are tagged trees, and some binary
tree on the species has per-locus quartet score at least the threshold. -/
def mlqst : Set MLQSTInstance :=
  {x | ∃ 𝒢 : Fin x.2.1.length → GeneTree (Fin x.1),
    (∀ i, (𝒢 i).IsTagged ∧ Encodes x.1 x.2.1[(i : ℕ)] (𝒢 i)) ∧
      ∃ T : Finset (Finset (Fin x.1)), IsBinaryTree T ∧ x.2.2 ≤ plScore 𝒢 T}

/-- **MLQST is NP-hard** (`sc:nphard`). The decision version of MLQST, with polynomial-time reductions
on multi-tape Turing machines. -/
theorem mlqst_npHard : NPHard encMLQST mlqst := by
  sorry

end AstralPro
