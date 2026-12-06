# Lafond and Scornavacca 2019: MQSST is NP-hard

M. Lafond, C. Scornavacca, *On the Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769
(2019), 1-17, [doi:10.1016/j.tcs.2018.10.005](https://doi.org/10.1016/j.tcs.2018.10.005),
Theorem 1: the problem of finding a species tree that shares the most quartets with a set of gene
trees (MQSST, ASTRAL's problem) is NP-hard, for input trees that are all binary. Their reduction is
from Cyclic Ordering, which Galil and Megiddo (1977) proved NP-complete. The formalization of ASTRAL,
[lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this repository
requires, formalizes the construction and the theorem; the statement here is proved from its parts.

## What ASTRAL-Pro uses

"Statistical Consistency": "Thus, like the MQSST, the MLQST is NP-hard (Lafond and Scornavacca
2019)". The gene trees of MLQST are rooted binary trees, so the reduction to MLQST
([`AstralPro.mlqst_npHard`](../../Hardness.lean#L284)) starts from Lafond and Scornavacca's instances, whose gene trees are
binary, and lists one gene for each species, so it reads the number of species in unary.

## In Lean

| Lean | Statement | Proved from |
| --- | --- | --- |
| [`mqsst_npHard_binary`](NPHard.lean) | MQSST is NP-hard on instances whose gene trees are binary trees on at least two species, with the number of species and the sides of the gene trees in unary (`lafond2019:thm:np-hard`) | lean4-astral's `toInstance`, the components of `computableInPolyTime_toInstance`, `mem_mqsst_toInstance_iff`, `isBinaryTree_geneTrees`, and [`External.GalilMegiddo1977.cyclicOrdering_npComplete`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/External/GalilMegiddo1977/NPComplete.lean#L22) |
| [`computableInPolyTime_toInstance_unary`](NPHard.lean) | Lafond and Scornavacca's construction runs in polynomial time with the number of species and the sides in unary | lean4-astral's polynomial-time certificates of its parts |
| [`isBinaryTree_toInstance`](NPHard.lean) | the gene trees of the construction are binary trees on at least two species | `isBinaryTree_geneTrees` |
