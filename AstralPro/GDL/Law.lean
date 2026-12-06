module

public import AstralPro.GDL.Model
public import Mathlib.Probability.Independence.Basic

/-!
# The GDL model is a probability distribution

The probabilities `GDLModel.edgeProb` of the histories of a lineage, given by conditioning on its
first event, add up to `1`: the linear birth–death process does not explode on an edge of finite
length (`hasSum_law`). The family survives with positive probability, so the law conditioned on
survival is a probability distribution (`hasSum_condLaw`), and independent samples of it exist
(`exists_isGDLSample`). The history with no event has probability `e^{-(λ+μ)L}` (`law_quiet`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology
open AstralProChallenge (IsGDLSample)

variable {X : Type*} [Fintype X] [DecidableEq X]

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

end GDLModel

/-- Samples exist, so that the statements about them are not vacuous. -/
theorem exists_isGDLSample (M : GDLModel X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℕ → Ω → History), IsGDLSample M P H := by
  sorry

end AstralPro
