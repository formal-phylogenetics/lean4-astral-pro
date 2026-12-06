module

public import AstralPro.Algorithm.Claim2
public import AstralPro.External.Mirarab2014.Theorem2
public import Astral.Approach.Relabel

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

namespace GeneTree

/-- The unrooted tree on species of the gene tree of `H` is the unrooted tree of `H`. -/
private theorem claim2_speciesTree_ofSpeciesTree (H : Finset (Finset X)) :
    (ofSpeciesTree H).speciesTree = unroot H := by
  have h : ∀ A : Finset X,
      (A.map (Fintype.equivFin X).toEmbedding).image (Fintype.equivFin X).symm = A := fun A => by
    rw [map_eq_image]
    exact Astral.image_symm_image _ A
  simp only [speciesTree, ofSpeciesTree, GeneTree.species, image_image, Function.comp_def, h,
    image_id']

/-- The gene tree of a binary rooted tree `H` on the species is tagged: its genes form a binary
rooted tree, the left child of each internal node is one of its children, and the species of the two
children are disjoint, the labels being injective. -/
private theorem claim2_isTagged_ofSpeciesTree {H : Finset (Finset X)} (hH : IsBinaryHierarchy H) :
    (ofSpeciesTree H).IsTagged := by
  set e := Fintype.equivFin X
  have hrel : (ofSpeciesTree H).clusters = Astral.relabel e H := by
    simp only [ofSpeciesTree, Astral.relabel, map_eq_image]
    rfl
  have hH' : IsHierarchy (ofSpeciesTree H).clusters := hrel ▸ Astral.isHierarchy_relabel e hH.1
  -- relabelling keeps a rooted tree binary
  have hbin : IsBinaryHierarchy (Astral.relabel e H) := by
    refine isBinaryHierarchy_iff_card_childClusters.2
      ⟨Astral.isHierarchy_relabel e hH.1, fun B hB h2 => ?_⟩
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    rw [card_image_of_injective _ e.injective] at h2
    rw [Astral.childClusters_relabel, Astral.relabel,
      card_image_of_injective _ (Astral.image_injective_equiv e)]
    exact (isBinaryHierarchy_iff_card_childClusters.1 hH).2 A hA h2
  refine ⟨hrel ▸ hbin, fun U hU h2 => ?_, fun U _ _ _ => ?_⟩
  · have hne : (childClusters (ofSpeciesTree H).clusters U).Nonempty :=
      card_pos.1 (by have := hH'.two_le_card_childClusters h2; omega)
    show (if h : (childClusters (ofSpeciesTree H).clusters U).Nonempty then h.choose else ∅) ∈ _
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hne h
  · exact (disjoint_image (Fintype.equivFin X).symm.injective).2 disjoint_sdiff

/-- On binary rooted gene trees, ASTRAL-Pro, with the gene trees tagged as speciations, returns a
tree exactly when ASTRAL, with their unrooted topologies, returns it (Claim 2). -/
private theorem claim2_proReturns_iff {k : ℕ} {G : Fin k → Finset (Finset X)}
    (hG : ∀ i, IsBinaryHierarchy (G i)) (T : Finset (Finset X)) :
    ProReturns (fun i => ofSpeciesTree (G i)) Astral.allBipartitions T ↔
      Astral.Returns (fun i => unroot (G i)) Astral.allBipartitions T := by
  have hc : ∀ T', IsProOutput (fun i => ofSpeciesTree (G i)) Astral.allBipartitions T' ↔
      Astral.IsAstralOutput (fun i => unroot (G i)) Astral.allBipartitions T' := by
    intro T'
    have h := claim2 (fun i => ofSpeciesTree (G i)) (fun i => claim2_isTagged_ofSpeciesTree (hG i))
      (fun _ _ _ => rfl) (fun _ => (Fintype.equivFin X).symm.bijective)
      Astral.isBipartition_of_mem_allBipartitions T'
    simpa only [claim2_speciesTree_ofSpeciesTree] using h
  unfold ProReturns Astral.Returns
  simp only [hc]

end GeneTree

/-- **Consistency under the MSC** (`sc:msc`). For independent gene trees under the multispecies
coalescent on a binary species tree, single-copy and tagged as speciations, the probability that
ASTRAL-Pro with all bipartitions returns the unrooted species tree tends to `1`. -/
theorem consistent_msc {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ProReturns (fun i : Fin k => GeneTree.ofSpeciesTree (G i ω))
      Astral.allBipartitions (unroot σ.clusters)}) atTop (𝓝 1) := by
  -- the gene trees are binary almost surely, and on binary gene trees ASTRAL-Pro returns what
  -- ASTRAL returns, which is the species tree with probability tending to `1`
  refine (External.Mirarab2014.theorem2_exact hσ hG).congr fun k => measure_congr ?_
  filter_upwards [Astral.ae_isBinaryHierarchy hG] with ω hω
  exact (GeneTree.claim2_proReturns_iff (fun i => hω i) _).symm

end AstralPro
