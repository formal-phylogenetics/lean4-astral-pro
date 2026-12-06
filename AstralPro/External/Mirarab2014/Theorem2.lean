module

public import Astral.Approach.Theorem2

/-!
# The statistical consistency of ASTRAL (Mirarab et al. 2014, Theorem 2)

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30(17) (2014), i541-i548, Section 2,
Theorem 2: "ASTRAL is a statistically consistent estimator of the species tree topology under the
multi-species coalescent model". ASTRAL-Pro uses it for ASTRAL run exactly, with all the
bipartitions of the species: on single-copy gene trees ASTRAL-Pro solves the same problem as ASTRAL,
"and thus, like ASTRAL, it is a statistically consistent estimator of the species tree under the
MSC".

The theorem is formalized in lean4-astral, the repository of Mirarab et al. 2014 in the collection,
as `Astral.theorem2_exact`; the statement here is proved from it.

## Conventions

As in lean4-astral: the species tree is a rooted tree with branch lengths
(`Phylogenetics.SpeciesTree`); the gene trees are independent rooted trees on the species, each with
the law of the multispecies coalescent on the species tree with one lineage per species
(`Astral.IsMSCSample`); ASTRAL's input after `k` genes is the list of the unrooted topologies of the
first `k` gene trees (`Astral.geneTrees`); and ASTRAL returns a tree when every tree that it can
return, whatever its rule for breaking ties, is that tree (`Astral.Returns`).
-/

@[expose] public section

namespace External.Mirarab2014

open Finset Phylogenetics MeasureTheory Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 2, ASTRAL run exactly** (`astral:thm2`, Mirarab et al. 2014, Section 2), formalized in
lean4-astral (`Astral.theorem2_exact`). ASTRAL run exactly is a statistically consistent estimator of
the species tree topology under the multispecies coalescent: for independent gene trees from the
multispecies coalescent on a binary species tree, the probability that ASTRAL with all the
bipartitions of the species returns the unrooted species tree tends to `1` as the number of gene
trees grows. -/
theorem theorem2_exact {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω) Astral.allBipartitions
      (unroot σ.clusters)}) atTop (𝓝 1) :=
  Astral.theorem2_exact hσ hG

end External.Mirarab2014
