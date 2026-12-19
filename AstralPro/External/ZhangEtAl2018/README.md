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

The ASTRAL-III paper, with Kane and Tao's theorem, is formalized in
[lean4-astral-iii](https://github.com/formal-phylogenetics/lean4-astral-iii), which this repository
requires, and Kane and Tao's paper in
[lean4-kane2017](https://github.com/formal-phylogenetics/lean4-kane2017), which lean4-astral-iii
requires. The statements below are over Kane and Tao's exponent and triples as lean4-kane2017 defines
them ([`Kane2017.p`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Defs.lean#L28), [`Kane2017.partitionTriples`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Defs.lean#L32)): the bound is
lean4-astral-iii's result (`External.KaneTao2017`), and the value of the exponent is lean4-kane2017's.

| Lean | Statement | Proof |
| --- | --- | --- |
| [`partitionBound`](PartitionBound.lean) | Kane and Tao 2017, Theorem 1: `#{(A₁, A₂, A) ∈ 𝒜³ : A = A₁ ⊎ A₂} ≤ #𝒜^{3/p}` for every finite family `𝒜` of finite sets | lean4-astral-iii's [`External.KaneTao2017.theorem1`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/b59d821ca072f4f6a90497c02d399cd7c0b30f4f/AstralIII/External/KaneTao2017/Theorem1.lean#L30) |
| [`three_div_p_lt`](PartitionBound.lean) | `3/p < 1.73` | lean4-kane2017's [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196), `3/p < 1.726` |
