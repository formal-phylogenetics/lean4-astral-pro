# ASTRAL-Pro (Zhang et al. 2020), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-astral-pro/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-astral-pro/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Chao Zhang, Celine Scornavacca, Erin K. Molloy and
Siavash Mirarab (2020), "ASTRAL-Pro: Quartet-Based Species-Tree Inference despite Paralogy",
Molecular Biology and Evolution 37(11), 3292-3307,
[doi:10.1093/molbev/msaa139](https://doi.org/10.1093/molbev/msaa139), with its Supplementary
Material and the corrigendum of 2021. ASTRAL-Pro estimates a species tree from gene family trees
with several copies of a gene per species: it tags the nodes of each rooted gene tree as speciations
or duplications, counts the quartets of genes whose topology is fixed by a speciation (one per class
of equivalent quartets), and finds the species tree that agrees with the most such classes (MLQST)
by ASTRAL's dynamic program with a new weight. The paper proves that the dynamic program solves the
problem (Theorem 1) and that its solution is statistically consistent under a model of gene
duplication and loss (Theorem 2).

Every mathematical claim of the paper and of its supplement is formalized and proved, by the paper's
arguments except where the audit report says otherwise (Theorem 2's uniqueness step), and Claim 2
for gene trees in which every species has a gene. The model of gene duplication and loss (GDL), a birth-death process of genes on the
species tree, is built here, with the proof that it is a probability distribution. The results the
paper cites come from the repositories of the collection that formalize them: ASTRAL's from
lean4-astral, and Kane and Tao's bound on partitioning clusters, behind the running time of Claim 3,
from lean4-astral-iii, with the value of its exponent from lean4-kane2017. The paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Definitions 1 to 7, the anchors and topologies of quartets, Propositions 1 and 2 | Proved |
| Lemmas 1 to 4 (the weight `w_pro` and formula (3)), Theorem 1 | Proved |
| Claim 1 (the score needs only a partially correct root) | Proved |
| Claim 2 (with only speciations, ASTRAL-Pro is ASTRAL) | Proved when every species has a gene; with missing species, the objectives are proved equal |
| Claim 3 (running time `O(D\|X\|^1.73)`) | Proved |
| Algorithm 1 (tagging and rooting) and Algorithm 2 (the search space) | Proved: costs, tags, running times, sizes |
| Proposition 3 and Theorem 2 (consistency under GDL, with Algorithm 2's `X`, with partially correct rootings) | Proved, with the GDL model built here |
| "Statistical Consistency": MLQST is NP-hard; consistency without duplication under the MSC | Proved |
| Figures 1 and 7, the dependence of the score on rooting and tagging, the failures of Algorithm 1 | Proved |
| Definition 8 (local posterior probability) | Defined, and proved equal to the local posterior probability of Sayyari and Mirarab (2016); the paper claims no property |
| Experiments | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/AstralPro/Challenge.lean`](palomar/AstralPro/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Proposition 1 ✓ | [`AstralPro.GeneTree.prop1`](AstralPro/Score/Quartets.lean#L1012) | Equivalent SQs (same species, same anchor LCA) have the same tree on species. |
| Lemma 2 ✓ | [`AstralPro.GeneTree.lemma2`](AstralPro/Score/Lemma2.lean#L1181) | At a speciation node `w`, the number of SQ classes mapped from left to a tripartition `P` is `QI_pro(P, M_w)`, formula (3). |
| Lemma 4 ✓ | [`AstralPro.lemma4`](AstralPro/Score/Lemmas.lean#L748) | The per-locus quartet score of a binary species tree is the sum of `w_pro` over its nodes. |
| Theorem 1 ✓ | [`AstralPro.theorem1`](AstralPro/Algorithm/Theorem1.lean#L206) | With all bipartitions, ASTRAL-Pro returns a tree, and every tree it can return, whatever the rule for breaking ties, solves MLQST. |
| Theorem 1, over all trees ✓ | [`AstralPro.theorem1_all_trees`](AstralPro/Algorithm/Theorem1.lean#L234) | It scores at least as much as every unrooted tree, binary or not. |
| Claim 1 ✓ | [`AstralPro.GeneTree.claim1`](AstralPro/Rooting/Claim1.lean#L1021) | Rerooting along a path of speciations keeps the tagged tree valid and its per-locus score. |
| Claim 2 | [`AstralPro.claim2`](AstralPro/Algorithm/Claim2.lean#L414) | With only speciations and every species present, ASTRAL-Pro and ASTRAL return the same trees. |
| Claim 3 | [`AstralPro.claim3`](AstralPro/Algorithm/RunningTime.lean#L91) | At most `D · (2\|X\| + 1)^1.73` evaluations of `QI_pro`. |
| Proposition 3 ✓ | [`AstralPro.GDLModel.prop3`](AstralPro/GDL/Prop3.lean#L1266) | Under GDL, every SQ of a correctly rooted and tagged gene tree has the topology of the species tree. |
| Theorem 2 ✓ | [`AstralPro.theorem2`](AstralPro/GDL/Theorem2.lean#L327), [`AstralPro.theorem2_returns`](AstralPro/GDL/Theorem2.lean#L338) | Under GDL, the probability that the species tree is the only solution of MLQST, and that ASTRAL-Pro returns it, tends to 1. |
| "Restricting to `X`" | [`AstralPro.theorem2_buildX`](AstralPro/GDL/Theorem2.lean#L358) | The same with the search space of Algorithm 2. |
| NP-hardness | [`AstralPro.mlqst_npHard`](AstralPro/Hardness.lean#L253) | The decision version of MLQST is NP-hard. |

The Challenge also compares [`AstralProChallenge.hasSum_condLaw`](palomar/AstralPro/Challenge.lean#L652) (the GDL law is a probability
distribution), [`AstralProChallenge.law_quiet`](palomar/AstralPro/Challenge.lean#L657) (the probability of no duplication and no loss is
`e^{-(λ+μ)L}`), [`AstralProChallenge.exists_isGDLSample`](palomar/AstralPro/Challenge.lean#L663) (samples exist) and
[`AstralProChallenge.figure1`](palomar/AstralPro/Challenge.lean#L670) (the gene tree of Figure 1 has ten classes and score 8), which tie the
Challenge's definitions to known values.

## What the audit found

| | Finding |
| --- | --- |
| E5 | Theorem 2's argument shows that the species tree attains the maximum score, not that it is the only tree that does, which consistency needs. The theorem holds: with probability tending to 1 a gene family has no duplication and no loss, and on its gene tree every other tree scores less. |
| E2 | A corrigendum (2021) corrects Definition 1 and the proof of Proposition 1; the formalization follows the corrected texts. |
| E1 | Figure 1's caption names the least common ancestors of the triples of its SQ as `u` or `v`; they are `u` and the root. |
| E8 | The first sentence of the proof of Lemma 1 equates "`P` can anchor `Q`" with "every tree with the node `P` matches `Q`", which is false as written; the proof does not use it. |
| E6, E7, E9, E10, E11 | Steps of the proofs of Propositions 1 and 3, Lemmas 2 to 4 and Claim 1 are left unstated; they hold and are proved along the paper's lines. |

The full list is in [REPORT.md](docs/AstralPro/REPORT.md). Every formal proof follows the paper's
argument, except Theorem 2's, which adds the step that gives uniqueness (E5; the argument of DISCO's
proof of its Theorem 1); see [REPORT.md](docs/AstralPro/REPORT.md), Section 7.

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the libraries it
  requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the results from
  prior work that each result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites
  ([`docs/AstralPro/paper_routes.tsv`](docs/AstralPro/paper_routes.tsv), written from the text, since the paper has no TeX source).
- Comparator accepts the Solution under the Lean and NanoDa kernels.
- AI agents reviewed the statements against the paper before the proofs, and the proofs against the
  paper's arguments afterwards. No person has reviewed the formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) (`Phylogenetics`) | hierarchies and unrooted trees, quartet trees, the recursion over allowed clusters for any weight of tripartitions, the restriction of a rooted tree to a set of leaves, counts of clusters |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) (`PhyloSpeciesTree`) | the hub's library |
| [lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral) (`PhyloAstral`) | the library of ASTRAL and the methods built on it: the local posterior probability of a branch (Sayyari, Mirarab 2016), for Definition 8 |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) (`Astral`) | ASTRAL (Mirarab et al. 2014): MQSST, its score, the nodes of unrooted trees and Lemma 1 of its supplement, its Theorem 2, and the NP-hardness of MQSST |
| [lean4-astral-iii](https://github.com/formal-phylogenetics/lean4-astral-iii) (`AstralIII`) | ASTRAL-III (Zhang et al. 2018): Kane and Tao's bound on partitioning clusters, for Claim 3 |
| [lean4-kane2017](https://github.com/formal-phylogenetics/lean4-kane2017) (`Kane2017`) | Kane and Tao (2017): the exponent `p` and the triples of the bound that Claim 3 uses, and the bounds on `3/p` that give Claim 3's exponent |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011), [lean4-complexity](https://github.com/vltanh/lean4-complexity), [cslib-frontier](https://github.com/cslib-community/cslib-frontier) | through lean4-astral: the multispecies coalescent, Cyclic Ordering and polynomial time |
| [lean4-astral-ii](https://github.com/formal-phylogenetics/lean4-astral-ii) (`AstralII`) | through lean4-astral-iii: ASTRAL-II (Mirarab, Warnow 2015) |

## Palomar

[`palomar/AstralPro/`](palomar/AstralPro) holds the Challenge, the Solution, the Comparator
configuration [`comparator.json`](palomar/AstralPro/comparator.json) and the metadata
[`formalization.yaml`](palomar/AstralPro/formalization.yaml). Run Comparator with
`lake env lake comparator --config=palomar/AstralPro/comparator.json`.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Directory | Holds |
| --- | --- |
| [`AstralPro/`](AstralPro) | the library: the Challenge's definitions (`Defs.lean`), the score and its lemmas (`Score/`), the dynamic program and the algorithms (`Algorithm/`), rooting (`Rooting/`), the GDL model and consistency (`GDL/`, `Consistency/`), the NP-hardness, the examples, and the results the paper cites (`External/`) |
| [`palomar/AstralPro/`](palomar/AstralPro) | the Challenge, the Solution, and the Palomar metadata |
| [`docs/AstralPro/`](docs/AstralPro) | the audit report, the credits, and the routes of the paper's proofs |
| [`scripts/`](scripts) | the audit, the route check and the documentation tools |

## Related work and credits

- The paper's place in the literature, from its precursors to the later work on its consistency
  questions: [REPORT.md](docs/AstralPro/REPORT.md), Section 10.
- Formalized with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill
  by AI agents (Claude Opus 5.5, in Claude Code), in December 2026, at the request and under the
  direction of The-Anh Vu-Le, the maintainer; no person has reviewed the proofs. How it was made:
  [CREDITS.md](docs/AstralPro/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
