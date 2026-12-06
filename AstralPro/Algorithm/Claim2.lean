module

public import AstralPro.Algorithm.Theorem1

/-!
# Claim 2: on gene trees with only speciations, ASTRAL-Pro is ASTRAL

Zhang et al. 2020, Claim 2 and "Statistical Consistency" ("When the input set `𝒢` has only speciation
nodes, the MLQST problem reduces to the MQSST problem solved by ASTRAL"). With only speciations, every
quartet of genes on four species is an SQ, alone in its equivalence class, so the per-locus score is
the quartet score, whatever the rooting (`plScore_eq_quartets`). For gene trees with one gene in each
species, this is ASTRAL's objective (`plScore_eq_score`), and ASTRAL-Pro and ASTRAL return the same
trees (`claim2`): both return exactly the optimal trees of one objective.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- All the internal nodes of `G` are tagged as speciations. -/
def GeneTree.OnlySpeciations (G : GeneTree X) : Prop := ∀ U ∈ G.internal, G.spec U = true

/-- The unrooted tree on species of a gene tree with one gene in each species: the sides of the
splits of its clusters, each gene replaced by its species. -/
def GeneTree.speciesTree (G : GeneTree X) : Finset (Finset X) :=
  unroot (G.clusters.image G.species)

/-- **The objective with only speciations** (`sc:reduce`, Claim 2). On a gene tree with only
speciation nodes, the per-locus score of `T` is the number of quartets of genes whose tree on species
matches `T`: the quartet score with missing species, whatever the rooting. -/
theorem plScore_eq_quartets {G : GeneTree X} (hG : G.IsTagged) (hS : G.OnlySpeciations)
    (T : Finset (Finset X)) :
    G.plScore T = #((univ.powersetCard 4).filter fun Q => G.Matches T Q) := by
  sorry

/-- **The MQSST objective** (`claim2:score`, Claim 2). For gene trees with only speciations and one gene
in each species, the per-locus score of a binary tree is ASTRAL's quartet score of it with respect to
the unrooted gene trees. -/
theorem plScore_eq_score {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (hS : ∀ i, (𝒢 i).OnlySpeciations) (hb : ∀ i, Function.Bijective (𝒢 i).label)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (plScore 𝒢 T : ℝ) = Astral.score (fun i => (𝒢 i).speciesTree) T := by
  sorry

/-- **Claim 2** (`claim2`). For gene trees with only speciation nodes and one gene in each species,
ASTRAL-Pro and ASTRAL, with the same bipartitions `𝒳`, return the same trees: a tree is an output of
one, under some rule for breaking ties, exactly when it is an output of the other. -/
theorem claim2 {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (hS : ∀ i, (𝒢 i).OnlySpeciations) (hb : ∀ i, Function.Bijective (𝒢 i).label)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, Astral.IsBipartition b)
    (T : Finset (Finset X)) :
    IsProOutput 𝒢 𝒳 T ↔ Astral.IsAstralOutput (fun i => (𝒢 i).speciesTree) 𝒳 T := by
  sorry

end AstralPro
