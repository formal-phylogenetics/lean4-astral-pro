# Mirarab et al. 2014 (ASTRAL)

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30(17) (2014), i541–i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462), with its
Supplementary Material. The paper `astral` of the catalog of lean4-phylo-species-tree, formalized in
[lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this repository requires.
Each result that ASTRAL-Pro's proofs use is restated here in ASTRAL's terms and proved from
lean4-astral's theorem.

## What ASTRAL-Pro uses

- Lemma 3's proof: "It is easy to show (see Mirarab et al. (2014)) that if `Ω(G|Q) ≅ S|α_G(Q)` there
  exist exactly two tripartitions `P¹` and `P²` in `P(S)` that imply a quartet topology that matches
  `Ω(G|Q)`": ASTRAL's supplement, Lemma 1.
- "Statistical Consistency": "the solution to the MQSST problem is a statistically consistent
  estimator of the species tree under the MSC model and thus ASTRAL-Pro is also statistically
  consistent in absence of duplication": ASTRAL's Theorem 2, the exact version.
- "Thus, like the MQSST, the MLQST is NP-hard (Lafond and Scornavacca 2019)": the NP-hardness of
  MQSST, which lean4-astral proves by Lafond and Scornavacca's reduction from Cyclic Ordering
  (M. Lafond, C. Scornavacca, *On the Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769
  (2019), Theorem 1), NP-complete by Galil and Megiddo (1977). The gene trees of MLQST are rooted
  binary trees, so the reduction to MLQST ([`AstralPro.mlqst_npHard`](../../Hardness.lean#L285)) starts from instances of MQSST
  whose gene trees are binary, and lists one gene for each species, so it reads the number of species
  in unary.

## In Lean

| Lean | Statement | Proved from |
| --- | --- | --- |
| [`lemma1`](Lemma1.lean) | a quartet tree displayed by a binary unrooted tree maps to exactly two of its nodes (`astral:supp:lemma1`) | [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L167) |
| [`theorem2_exact`](Theorem2.lean) | ASTRAL run exactly is statistically consistent under the multispecies coalescent (`astral:thm2`) | [`Astral.theorem2_exact`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L332) |
| [`mqsst_npHard_binary`](NPHard.lean) | MQSST is NP-hard on instances whose gene trees are binary trees on at least two species, with the number of species and the sides of the gene trees in unary (`astral:np-hard`) | lean4-astral's `toInstance`, the components of `computableInPolyTime_toInstance`, `mem_mqsst_toInstance_iff`, `isBinaryTree_geneTrees`, and [`External.GalilMegiddo1977.cyclicOrdering_npComplete`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/External/GalilMegiddo1977/NPComplete.lean#L22) |
| [`computableInPolyTime_toInstance_unary`](NPHard.lean) | Lafond and Scornavacca's construction runs in polynomial time with the number of species and the sides in unary | lean4-astral's polynomial-time certificates of its parts |
| [`isBinaryTree_toInstance`](NPHard.lean) | the gene trees of the construction are binary trees on at least two species | `isBinaryTree_geneTrees` |
