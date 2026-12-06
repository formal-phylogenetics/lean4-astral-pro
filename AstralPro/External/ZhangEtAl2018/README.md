# Zhang, Rabiee, Sayyari, Mirarab 2018 (ASTRAL-III): the bound on partitioning clusters

C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, *ASTRAL-III: polynomial time species tree
reconstruction from partially resolved gene trees*, BMC Bioinformatics 19 (Suppl. 6) (2018), 153,
[doi:10.1186/s12859-018-2129-y](https://doi.org/10.1186/s12859-018-2129-y), and D. Kane, T. Tao,
*A bound on partitioning clusters*, Electron. J. Combin. 24(2) (2017), P2.31
([arXiv:1702.00912](https://arxiv.org/abs/1702.00912)).

## What ASTRAL-Pro uses

Claim 3's sketch of proof: "By only counting each unique gene tree tripartition once against each
species tree tripartition, the running time of ASTRAL-Pro becomes `O(D|X|^1.73)` (by an argument that
is identical to that provided for ASTRAL-III ... and follows from results of Kane and Tao (2017))."
ASTRAL-III bounds the work of the dynamic program by the number of triples `(A₁, A₂, A)` of allowed
clusters with `A = A₁ ⊎ A₂`; Kane and Tao's Theorem 1 bounds that number by `|X|^{3/p}`,
`p = log₃(27/4)`, and `3/p < 1.73`.

## In Lean

| Lean | Statement | Status |
| --- | --- | --- |
| [`PartitionBound`](PartitionBound.lean) | Kane and Tao 2017, Theorem 1: `#{(A₁, A₂, A) ∈ 𝒜³ : A = A₁ ⊎ A₂} ≤ #𝒜^{3/p}` for every finite family `𝒜` of finite sets | a hypothesis of Claim 3 |
| [`three_div_p_lt`](PartitionBound.lean) | `3/p < 1.73` | proved |

The ASTRAL-III paper, with Kane and Tao's theorem, is formalized in its own repository of the
collection, lean4-astral-iii. Until that repository is published, `PartitionBound` is a named
hypothesis of the statements that use it ([`AstralPro.claim3`](../../Algorithm/RunningTime.lean#L128), [`AstralPro.claim3_buildX`](../../Algorithm/RunningTime.lean#L172)); then this
module requires it and proves `PartitionBound` from its theorem.
