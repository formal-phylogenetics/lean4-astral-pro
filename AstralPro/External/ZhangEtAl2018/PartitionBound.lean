module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Prod

/-!
# The bound on partitioning clusters behind ASTRAL-III's running time

C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, *ASTRAL-III: polynomial time species tree reconstruction
from partially resolved gene trees*, BMC Bioinformatics 19 (2018), 153, bound the work of ASTRAL's
dynamic program by the number of triples `(A₁, A₂, A)` of clusters of `X* ∪ {S}` with
`A = A₁ ⊎ A₂`, which D. Kane and T. Tao, *A bound on partitioning clusters*, Electron. J. Combin. 24
(2017), P2.31, Theorem 1, bound by `|X|^{3/p}` with `p = log₃(27/4)`, so `3/p < 1.726`. ASTRAL-Pro's
Claim 3 cites this argument ("identical to that provided for ASTRAL-III ... and follows from results
of Kane and Tao (2017)").

The ASTRAL-III paper is formalized in its own repository of the collection, lean4-astral-iii, which
proves Kane and Tao's Theorem 1. Until that repository is published, the bound is a hypothesis,
`PartitionBound`, of the statements that use it (Claim 3); it is stated here as Kane and Tao state it.
-/

@[expose] public noncomputable section

namespace External.ZhangEtAl2018

open Finset

/-- `p = log₃(27/4)` (Kane, Tao 2017, Theorem 1). -/
def p : ℝ := Real.logb 3 (27 / 4)

/-- The triples `(A₁, A₂, A)` of members of `𝒜` with `A = A₁ ⊎ A₂`. -/
def partitionTriples {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) :
    Finset (Finset α × Finset α × Finset α) :=
  (𝒜 ×ˢ 𝒜 ×ˢ 𝒜).filter fun t => Disjoint t.1 t.2.1 ∧ t.1 ∪ t.2.1 = t.2.2

/-- **Kane and Tao 2017, Theorem 1**, as ASTRAL-III's running-time argument uses it: for every finite
family `𝒜` of finite sets, the number of triples `(A₁, A₂, A) ∈ 𝒜³` with `A = A₁ ⊎ A₂` is at most
`|𝒜|^{3/p}`. A hypothesis until lean4-astral-iii, which proves it, is published. -/
def PartitionBound : Prop :=
  ∀ (α : Type*) [DecidableEq α] (𝒜 : Finset (Finset α)),
    (#(partitionTriples 𝒜) : ℝ) ≤ (#𝒜 : ℝ) ^ (3 / p)

/-- `3/p < 1.73`. -/
theorem three_div_p_lt : 3 / p < 1.73 := by
  sorry

end External.ZhangEtAl2018
