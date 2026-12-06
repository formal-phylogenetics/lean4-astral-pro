module

public import AstralPro.Defs
public import AstralPro.Bridge
public import AstralPro.Score.Loci
public import AstralPro.Score.AnchorLCA
public import AstralPro.Rooting.Outputs
public import AstralPro.Examples.Dependence
public import AstralPro.GDL.Rooting
public import AstralPro.Score.Lemmas
public import AstralPro.Algorithm.Claim2
public import AstralPro.Algorithm.RunningTime
public import AstralPro.GDL.Theorem2
public import AstralPro.Consistency.MSC
public import AstralPro.Hardness
public import AstralPro.LocalPP
public import AstralPro.Examples.Figures

/-! # ASTRAL-Pro (Zhang et al. 2020): the proofs of the statements of record

Restates each theorem of `AstralPro.Challenge` word for word, in the namespace `AstralProChallenge`,
and proves it from the library, through the agreement of the Challenge's definitions with the
library's (`AstralPro.Bridge`). It is the entry point of the library. -/

@[expose] public noncomputable section

namespace AstralProChallenge

open Finset MeasureTheory Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

set_option linter.unusedSectionVars false in
/-- **Proposition 1.** Equivalent SQs `Q₁`, `Q₂` of a tagged tree have the same rooted tree on
species: `Ω(G|Q₁) ≅ Ω(G|Q₂)`. -/
theorem prop1 {G : GeneTree X} (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁)
    (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) : G.speciesClusters Q₁ = G.speciesClusters Q₂ := by
  exact AstralPro.GeneTree.prop1 ((AstralPro.Bridge.isTagged_iff G).2 hG) h₁ h₂ h

/-- **Lemma 2 (formula (3)).** For a speciation node `w` of a tagged tree, with left child `w₁` and
right child `w₂`, and a tripartition `P` of the species, the number of species sets `α_G(Q)` of the
quartets `Q` with `Q →^w P` is `QI_pro(P, M_w)`, with `M_w = (α_G(w₁)|α_G(w₂)|M₃)`. -/
theorem lemma2 {G : GeneTree X} (hG : G.IsTagged) {w : Finset (Fin G.m)} (hw : w ∈ G.internal)
    (hs : G.spec w = true) {P₁ P₂ P₃ : Finset X} (hP : IsTripartition P₁ P₂ P₃) :
    (#(G.mappedSpecies w {P₁, P₂, P₃}) : ℝ) = G.qiProNode P₁ P₂ P₃ w := by
  rw [AstralPro.Bridge.mappedSpecies_eq]
  exact AstralPro.GeneTree.lemma2 ((AstralPro.Bridge.isTagged_iff G).2 hG) hw hs
    ((AstralPro.Bridge.isTripartition_iff _ _ _).1 hP)

/-- **Lemma 4.** The per-locus quartet score of a binary species tree is the sum of the weights
`w_pro` of its nodes: `q(S, 𝒢) = Σ_{P ∈ P(S)} w_pro(P)`. -/
theorem lemma4 {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (plScore 𝒢 T : ℝ) = ∑ P ∈ vertices T, wProNode 𝒢 P := by
  rw [AstralPro.Bridge.vertices_eq]
  exact AstralPro.lemma4 𝒢 (fun i => (AstralPro.Bridge.isTagged_iff (𝒢 i)).2 (h𝒢 i)) hT

/-- **Theorem 1.** With all the bipartitions of the species, ASTRAL-Pro returns a tree, and every tree
it can return, whatever the rule for breaking ties, is an optimal solution of the MLQST problem. -/
theorem theorem1 [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged) :
    (∃ T, IsProOutput 𝒢 allBipartitions T) ∧
      ∀ T, IsProOutput 𝒢 allBipartitions T → IsMLQSTOptimal 𝒢 T := by
  obtain ⟨h₁, h₂⟩ := AstralPro.theorem1 𝒢 (fun i => (AstralPro.Bridge.isTagged_iff (𝒢 i)).2 (h𝒢 i))
  refine ⟨?_, fun T hT => (AstralPro.Bridge.isMLQSTOptimal_iff 𝒢 T).1 (h₂ T ?_)⟩
  · obtain ⟨T, hT⟩ := h₁
    exact ⟨T, (AstralPro.Bridge.isProOutput_iff _ _ _).2 hT⟩
  · exact (AstralPro.Bridge.isProOutput_iff _ _ _).1 hT

/-- **Theorem 1, over all trees.** A tree that ASTRAL-Pro returns with all bipartitions scores at
least as much as every unrooted tree on the species, binary or not. -/
theorem theorem1_all_trees [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) {T : Finset (Finset X)}
    (hT : IsProOutput 𝒢 allBipartitions T) {T' : Finset (Finset X)} (hT' : IsUnrootedTree T') :
    plScore 𝒢 T' ≤ plScore 𝒢 T := by
  exact AstralPro.theorem1_all_trees 𝒢 (fun i => (AstralPro.Bridge.isTagged_iff (𝒢 i)).2 (h𝒢 i))
    ((AstralPro.Bridge.isProOutput_iff _ _ _).1 hT) hT'

set_option linter.unusedSectionVars false in
/-- **Claim 1.** If all the nodes on the path between the root and the node `U` are tagged as
speciations, rerooting `G` on any branch of that path gives a tagged tree with the same per-locus
score with respect to every species tree. -/
theorem claim1 {G : GeneTree X} (hG : G.IsTagged) {U C : Finset (Fin G.m)} (hU : U ∈ G.clusters)
    (hpath : ∀ V ∈ G.internal, U ⊆ V → G.spec V = true) (hC : C ∈ G.clusters) (hUC : U ⊆ C)
    (hCu : C ≠ univ) :
    (G.reroot C).IsTagged ∧ ∀ T : Finset (Finset X), (G.reroot C).plScore T = G.plScore T := by
  -- the library's Claim 1 does not need `U` to be a node
  have _ := hU
  obtain ⟨h₁, h₂⟩ := AstralPro.GeneTree.claim1 ((AstralPro.Bridge.isTagged_iff G).2 hG) hpath hC
    hUC hCu
  exact ⟨(AstralPro.Bridge.isTagged_iff _).1 h₁, h₂⟩

/-- **Proposition 3.** Under the GDL model, every SQ of every correctly tagged and rooted gene tree
has the topology of the species tree. -/
theorem prop3 (M : GDLModel X) {h : History} (hh : M.condLaw h ≠ 0) :
    (M.observed h).IsTagged ∧
      ∀ Q ∈ (M.observed h).sqs, (M.observed h).Matches (unroot M.σ.clusters) Q := by
  obtain ⟨h₁, h₂⟩ := AstralPro.GDLModel.prop3 M hh
  exact ⟨(AstralPro.Bridge.isTagged_iff _).1 h₁, h₂⟩

/-- **Theorem 2.** Under the GDL model, the solution of the MLQST problem is a statistically
consistent estimator of the species tree for correctly rooted and tagged gene trees: the probability
that the unrooted species tree is the only optimal solution tends to `1`. -/
theorem theorem2 (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ∀ T, IsMLQSTOptimal (gdlGeneTrees M H k ω) T ↔
      T = unroot M.σ.clusters}) atTop (𝓝 1) := by
  have h := AstralPro.theorem2 M hH
  simp only [AstralPro.Bridge.isMLQSTOptimal_iff] at h
  exact h

/-- **Theorem 2, ASTRAL-Pro.** The probability that ASTRAL-Pro with all bipartitions returns the
unrooted species tree, whatever its rule for breaking ties, tends to `1`. -/
theorem theorem2_returns (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ProReturns (gdlGeneTrees M H k ω) allBipartitions
      (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  have h := AstralPro.theorem2_returns M hH
  simp only [← AstralPro.Bridge.proReturns_iff] at h
  exact h

/-- The GDL law conditioned on survival is a probability distribution. -/
theorem hasSum_condLaw (M : GDLModel X) : HasSum M.condLaw 1 := by
  exact AstralPro.GDLModel.hasSum_condLaw M

/-- The probability of the history with no event is `e^{-(λ+μ) L}`, `L` the total length of the
species tree, edge above the root included. -/
theorem law_quiet (M : GDLModel X) :
    M.law (M.quiet univ) =
      Real.exp (-(M.dupRate + M.lossRate) * ∑ A ∈ M.σ.clusters, M.edge A) := by
  exact AstralPro.GDLModel.law_quiet M

/-- Samples of gene families exist, so that Theorem 2 is not vacuous. -/
theorem exists_isGDLSample (M : GDLModel X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℕ → Ω → History), IsGDLSample M P H := by
  exact AstralPro.exists_isGDLSample M

/-- **Figure 1.** The gene tree of Figure 1 is a tagged tree, the species tree is binary, the gene tree
has ten equivalence classes of SQs, and its per-locus quartet score is `8`. -/
theorem figure1 :
    Figure1.geneTree.IsTagged ∧ IsBinaryTree Figure1.speciesTree ∧
      #(Figure1.geneTree.sqs.image fun Q => (Figure1.geneTree.species Q,
        Figure1.geneTree.anchorLCA Q)) = 10 ∧
      Figure1.geneTree.plScore Figure1.speciesTree = 8 := by
  obtain ⟨h₁, h₂⟩ := AstralPro.Figure1.isTagged
  exact ⟨(AstralPro.Bridge.isTagged_iff _).1 h₁, h₂, AstralPro.Figure1.score_example⟩

end AstralProChallenge
