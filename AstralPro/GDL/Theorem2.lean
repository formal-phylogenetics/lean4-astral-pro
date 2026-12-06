module

public import AstralPro.GDL.Model
public import AstralPro.Algorithm.SearchSpace
public import AstralPro.Rooting.Claim1
public import AstralPro.Algorithm.TagAndRoot
public import Mathlib.Probability.Independence.Basic

/-!
# Proposition 3 and Theorem 2: statistical consistency under GDL

Zhang et al. 2020, "Statistical Consistency". Proposition 3: under the GDL model, every SQ of a
correctly tagged and rooted gene tree has the topology of the species tree. Its proof maps each node
of the gene tree to the node of the species tree where its event happened (a reconciliation,
`GeneTree.IsReconciled`); the observed gene trees of the model are reconciled with the species tree
(`observed_isReconciled`). Theorem 2: the solution of the MLQST problem is a statistically consistent
estimator of the species tree for correctly rooted and tagged gene trees; also with the search space
of Algorithm 2 ("restricting to `X` does not impact statistical consistency") and with partially
correct rootings ("Results", with Claim 1).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology
open AstralProChallenge (IsGDLSample)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A reconciliation `ρ` of the tagged gene tree `G` with the rooted species tree `σ` (its clusters):
each node of `G` goes to the node of `σ` at or above which its event happened. A gene goes to its
species, a node lies below the nodes of its ancestors, and the two children of a speciation go below
the two children of its node. -/
structure GeneTree.IsReconciled (G : GeneTree X) (σ : Finset (Finset X))
    (ρ : Finset (Fin G.m) → Finset X) : Prop where
  mem : ∀ U ∈ G.clusters, ρ U ∈ σ
  leaf : ∀ g, ρ {g} = {G.label g}
  mono : ∀ U ∈ G.clusters, ∀ V ∈ G.clusters, U ⊆ V → ρ U ⊆ ρ V
  spec : ∀ U ∈ G.internal, G.spec U = true → ∃ A₁ ∈ childClusters σ (ρ U),
    ∃ A₂ ∈ childClusters σ (ρ U), A₁ ≠ A₂ ∧ ρ (G.left U) ⊆ A₁ ∧ ρ (G.right U) ⊆ A₂

/-- **Proposition 3, from a reconciliation** (`prop3:reconciled`). Every SQ of a tagged gene tree reconciled with
the rooted species tree `σ` has the topology of `σ`. -/
theorem prop3_of_isReconciled {G : GeneTree X} (hG : G.IsTagged) {σ : Finset (Finset X)}
    (hσ : IsHierarchy σ) {ρ : Finset (Fin G.m) → Finset X} (hρ : G.IsReconciled σ ρ)
    {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) : G.Matches (unroot σ) Q := by
  sorry

namespace GDLModel

variable (M : GDLModel X)

/-- **The GDL model is a probability distribution**: the probabilities of the histories of the
family add up to `1` (the birth–death process does not explode). -/
theorem hasSum_law : HasSum M.law 1 := by
  sorry

/-- The probabilities of the histories are nonnegative. -/
theorem law_nonneg (h : History) : 0 ≤ M.law h := by
  sorry

/-- The family survives with positive probability. -/
theorem survival_pos : 0 < M.survival := by
  sorry

/-- The law conditioned on survival is a probability distribution. -/
theorem hasSum_condLaw : HasSum M.condLaw 1 := by
  sorry

/-- **The history with no event** has probability `e^{-(λ+μ) L}`, where `L` is the total length of
the species tree, edge above the root included. -/
theorem law_quiet :
    M.law (M.quiet univ) =
      Real.exp (-(M.dupRate + M.lossRate) * ∑ A ∈ M.σ.clusters, M.edge A) := by
  sorry

/-- **The support of the model** (`prop3:support`). The observed gene tree of a history of positive
probability is a tagged tree, correctly rooted and tagged, reconciled with the species tree. -/
theorem observed_isReconciled {h : History} (hh : M.law h ≠ 0) (hs : M.Survives h) :
    (M.obs h).IsTagged ∧ ∃ ρ, (M.obs h).IsReconciled M.σ.clusters ρ := by
  sorry

/-- **Proposition 3** (`prop3`). Under the GDL model, every SQ of every correctly tagged and rooted
gene tree has the topology of the species tree. -/
theorem prop3 {h : History} (hh : M.condLaw h ≠ 0) :
    (M.obs h).IsTagged ∧
      ∀ Q ∈ (M.obs h).sqs, (M.obs h).Matches (unroot M.σ.clusters) Q := by
  sorry

/-- **The species tree maximizes the per-locus score** (`sc:max`). On every observed gene tree, the
unrooted species tree scores at least as much as every tree. -/
theorem plScore_le {h : History} (hh : M.condLaw h ≠ 0) (T : Finset (Finset X)) :
    (M.obs h).plScore T ≤ (M.obs h).plScore (unroot M.σ.clusters) := by
  sorry

end GDLModel

/-- Samples exist, so that the statements about them are not vacuous. -/
theorem exists_isGDLSample (M : GDLModel X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℕ → Ω → History), IsGDLSample M P H := by
  sorry

/-- **Theorem 2** (`thm2`). Under the GDL model, the solution of the MLQST problem is a statistically
consistent estimator of the species tree for correctly rooted and tagged gene trees: the probability
that the unrooted species tree is the only optimal solution tends to `1`. -/
theorem theorem2 (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ∀ T, IsMLQSTOptimal (gdlTrees M H k ω) T ↔
      T = unroot M.σ.clusters}) atTop (𝓝 1) := by
  sorry

/-- **Theorem 2, ASTRAL-Pro** (`thm2:returns`, with Theorem 1). The probability that ASTRAL-Pro with all
bipartitions returns the unrooted species tree, whatever its rule for breaking ties, tends to `1`. -/
theorem theorem2_returns (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ProReturns (gdlTrees M H k ω) Astral.allBipartitions
      (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **Restricting to `X`** (`sc:X`). ASTRAL-Pro with the search space of Algorithm 2 is statistically
consistent under GDL, whatever ASTRAL-III's methods add to `X` and for every tree completion that
leaves a tree on all the species unchanged: each bipartition of the species tree appears in `X` with
probability tending to `1`. -/
theorem theorem2_buildX (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H)
    (𝒳₃ : ℕ → Ω → Finset (Finset (Finset X))) (h𝒳₃ : ∀ k ω, ∀ b ∈ 𝒳₃ k ω, Astral.IsBipartition b)
    (complete : Finset (Finset X) → Finset (Finset X))
    (hc : ∀ t, IsHierarchy t → complete t = t) :
    Tendsto (fun k => P {ω | ProReturns (gdlTrees M H k ω)
      (buildX (gdlTrees M H k ω) (𝒳₃ k ω) complete) (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- Rerooting on the branch above `C`, or keeping the root when `C` is all the genes. -/
def GeneTree.rerootOrKeep (G : GeneTree X) (C : Finset (Fin G.m)) : GeneTree X :=
  if C = univ then G else G.reroot C

/-- **Partially correct rooting** (`res:partial-root`). ASTRAL-Pro stays statistically consistent
when each observed gene tree is rerooted on a branch whose upper end and the path from it to the true
root are speciations (Claim 1). -/
theorem theorem2_partial_root (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H)
    (C : ∀ h : History, Finset (Fin (M.obs h).m))
    (hC : ∀ h, C h ∈ (M.obs h).clusters ∧
      ∀ V ∈ (M.obs h).internal, C h ⊂ V → (M.obs h).spec V = true) :
    Tendsto (fun k => P {ω | ProReturns (fun i : Fin k => (M.obs (H i ω)).rerootOrKeep
      (C (H i ω))) Astral.allBipartitions (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **Tagging can fail** (`disc:tags`, Discussion: "The algorithm we use is not guaranteed to find the
correct tags or the root under complex scenarios involving gene duplication and subsequent losses").
A gene family of positive probability whose correct tag at a node differs from the tag that
Algorithm 1 gives it. -/
theorem tagging_can_fail :
    ∃ (M : GDLModel (Fin 2)) (h : History), M.condLaw h ≠ 0 ∧
      ∃ U ∈ (M.obs h).internal,
        (M.obs h).spec U ≠ tagSpec (M.obs h).clusters (M.obs h).label U := by
  sorry

end AstralPro
