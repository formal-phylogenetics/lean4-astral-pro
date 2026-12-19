module

public import AstralIII.External.KaneTao2017.Theorem1
public import Kane2017.Section1.Theorem1

/-!
# The bound on partitioning clusters behind ASTRAL-III's running time

C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, *ASTRAL-III: polynomial time species tree reconstruction
from partially resolved gene trees*, BMC Bioinformatics 19 (2018), 153, bound the work of ASTRAL's
dynamic program by the number of triples `(A₁, A₂, A)` of clusters of `X* ∪ {S}` with
`A = A₁ ⊎ A₂`, which D. Kane and T. Tao, *A bound on partitioning clusters*, Electron. J. Combin. 24
(2017), P2.31, Theorem 1, bound by `|X|^{3/p}` with `p = log₃(27/4)`, so `3/p < 1.726`. ASTRAL-Pro's
Claim 3 cites this argument ("identical to that provided for ASTRAL-III ... and follows from results
of Kane and Tao (2017)").

The ASTRAL-III paper is formalized in lean4-astral-iii and Kane and Tao's paper in lean4-kane2017,
both of which this repository requires. The statements below are over Kane and Tao's exponent `p`
and triples as lean4-kane2017 defines them (`Kane2017.p`, `Kane2017.partitionTriples`): the bound is
lean4-astral-iii's `External.KaneTao2017.theorem1`, and the value of the exponent comes from
lean4-kane2017's `Kane2017.three_div_p_bounds`.
-/

@[expose] public section

namespace External.ZhangEtAl2018

open Finset

/-- **Kane and Tao 2017, Theorem 1** (`astral-iii:kanetao:thm1`), as ASTRAL-III's running-time
argument uses it: for every finite family `𝒜` of finite sets, the number of triples
`(A₁, A₂, A) ∈ 𝒜³` with `A = A₁ ⊎ A₂` is at most `|𝒜|^{3/p}`. lean4-astral-iii's
`External.KaneTao2017.theorem1`. -/
theorem partitionBound {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) :
    (#(Kane2017.partitionTriples 𝒜) : ℝ) ≤ (#𝒜 : ℝ) ^ (3 / Kane2017.p) :=
  External.KaneTao2017.theorem1 𝒜

/-- `3/p < 1.73` (`astral-iii:kanetao:exponent`), the exponent of Claim 3: lean4-kane2017's
`Kane2017.three_div_p_bounds` gives `3/p < 1.726`. -/
theorem three_div_p_lt : 3 / Kane2017.p < 1.73 :=
  Kane2017.three_div_p_bounds.2.1.trans (by norm_num)

end External.ZhangEtAl2018
