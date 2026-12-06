module

public import AstralPro.Algorithm.Claim2
public import Astral.Approach.Theorem2

/-!
# Statistical consistency under the multispecies coalescent

Zhang et al. 2020, "Statistical Consistency and Local Support" and "Statistical Consistency": "Under
the MSC model and in the absence of gene duplication and gene loss, gene trees are single-copy. For
single-copy gene trees, ASTRAL-Pro solves the same problem as ASTRAL and thus, like ASTRAL, it is a
statistically consistent estimator of the species tree under the MSC model given a random sample of
error-free gene trees (Mirarab et al. 2014)." The rooted gene trees of the multispecies coalescent,
with one gene per species and every node tagged as a speciation, are the input
(`GeneTree.ofSpeciesTree`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The rooted tree `H` on the species, with one gene per species and every node tagged as a
speciation, as a gene tree. -/
def GeneTree.ofSpeciesTree (H : Finset (Finset X)) : GeneTree X where
  m := Fintype.card X
  clusters := H.image fun A => A.map (Fintype.equivFin X).toEmbedding
  label := (Fintype.equivFin X).symm
  left U := if h : (childClusters (H.image fun A => A.map (Fintype.equivFin X).toEmbedding) U).Nonempty
    then h.choose else ∅
  spec _ := true

/-- **Consistency under the MSC** (`sc:msc`). For independent gene trees under the multispecies
coalescent on a binary species tree, single-copy and tagged as speciations, the probability that
ASTRAL-Pro with all bipartitions returns the unrooted species tree tends to `1`. -/
theorem consistent_msc {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ProReturns (fun i : Fin k => GeneTree.ofSpeciesTree (G i ω))
      Astral.allBipartitions (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

end AstralPro
