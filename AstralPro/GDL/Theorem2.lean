module

public import AstralPro.GDL.Law
public import AstralPro.GDL.Prop3
public import AstralPro.Algorithm.SearchSpace

/-!
# Theorem 2: statistical consistency under GDL

Zhang et al. 2020, "Statistical Consistency", Theorem 2: the solution of the MLQST problem is a statistically consistent
estimator of the species tree for correctly rooted and tagged gene trees; also with the search space
of Algorithm 2 ("restricting to `X` does not impact statistical consistency") and with partially
correct rootings ("Results", with Claim 1).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology
open AstralProChallenge (IsGDLSample)

variable {X : Type*} [Fintype X] [DecidableEq X]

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

end AstralPro
