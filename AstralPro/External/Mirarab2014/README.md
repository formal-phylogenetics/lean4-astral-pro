# Mirarab et al. 2014 (ASTRAL): MQSST is NP-hard

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30(17) (2014), i541–i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462), Section 2:
"This optimization problem is NP-hard". The paper `astral` of the catalog of
lean4-phylo-species-tree, formalized in lean4-astral, which proves the claim (`Astral.mqsst_npHard`)
by Lafond and Scornavacca's reduction from Cyclic Ordering (M. Lafond, C. Scornavacca, *On the
Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769 (2019), Theorem 1), NP-complete by
Galil and Megiddo (1977).

## What ASTRAL-Pro uses

"Statistical Consistency": "When the input set `𝒢` has only speciation nodes, the MLQST problem
reduces to the MQSST problem solved by ASTRAL. Thus, like the MQSST, the MLQST is NP-hard (Lafond
and Scornavacca 2019)." The gene trees of MLQST are rooted binary trees, so the reduction of MQSST
to MLQST (`AstralPro.mlqst_npHard`) starts from instances of MQSST whose gene trees are binary, and
lists one gene for each species, so it reads the number of species in unary.

## In Lean

| Lean | Statement | Status |
| --- | --- | --- |
| [`mqsst_npHard_binary`](NPHard.lean) | MQSST is NP-hard (`astral:np-hard`), on instances whose gene trees are binary trees on at least two species, with the number of species and the sides of the gene trees in unary | proved from lean4-astral's `toInstance`, `computableInPolyTime_toInstance`'s components, `mem_mqsst_toInstance_iff`, `isBinaryTree_geneTrees`, and `External.GalilMegiddo1977.cyclicOrdering_npComplete` |
| [`computableInPolyTime_toInstance_unary`](NPHard.lean) | Lafond and Scornavacca's construction runs in polynomial time with the number of species and the sides in unary | proved |
| [`isBinaryTree_toInstance`](NPHard.lean) | the gene trees of the construction are binary trees on at least two species | proved |
