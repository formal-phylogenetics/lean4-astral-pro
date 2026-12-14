# Mirarab et al. 2014 (ASTRAL)

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30(17) (2014), i541–i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462), with its
Supplementary Material. The paper `astral` of the catalog of lean4-phylo-species-tree, formalized in
[lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this repository requires.

## What ASTRAL-Pro uses

- Lemma 3's proof: "It is easy to show (see Mirarab et al. (2014)) that if `Ω(G|Q) ≅ S|α_G(Q)` there
  exist exactly two tripartitions `P¹` and `P²` in `P(S)` that imply a quartet topology that matches
  `Ω(G|Q)`": ASTRAL's supplement, Lemma 1.
- "Statistical Consistency": "the solution to the MQSST problem is a statistically consistent
  estimator of the species tree under the MSC model and thus ASTRAL-Pro is also statistically
  consistent in absence of duplication": ASTRAL's Theorem 2, the exact version.

## In Lean

[lean4-astral-iii](https://github.com/formal-phylogenetics/lean4-astral-iii), which this repository
requires, and [lean4-astral-ii](https://github.com/formal-phylogenetics/lean4-astral-ii), which
lean4-astral-iii requires, restate these results in ASTRAL's terms, in the namespace
`External.Mirarab2014`, each proved from lean4-astral's theorem. Declaration names are global, so this
repository uses their statements, through lean4-astral-iii's module
[`AstralIII.External.Mirarab2014.Results`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/07b4947125830bd40ec6e22989754287a207944f/AstralIII/External/Mirarab2014/Results.lean).

| Lean | Statement | Restated in | Proved from |
| --- | --- | --- | --- |
| [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/f6b56dc92665c4e5a5367aeeedd18d876c0909c5/AstralII/External/Mirarab2014/Tripartitions.lean#L35) | a quartet tree displayed by an unrooted tree maps to exactly two of its nodes (`astral:supp:lemma1`); Lemma 3's proof uses it for a binary tree | lean4-astral-ii | [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/453397afa0eefdaa97c90135fdc6456ec14335ce/Astral/Approach/Tripartitions.lean#L167) |
| [`External.Mirarab2014.theorem2_exact`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/07b4947125830bd40ec6e22989754287a207944f/AstralIII/External/Mirarab2014/Results.lean#L44) | ASTRAL run exactly is statistically consistent under the multispecies coalescent (`astral:thm2`) | lean4-astral-iii | [`Astral.theorem2_exact`](https://github.com/formal-phylogenetics/lean4-astral/blob/453397afa0eefdaa97c90135fdc6456ec14335ce/Astral/Approach/Theorem2.lean#L332) |
