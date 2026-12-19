# Audit of the paper and the formalization

Paper: C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: Quartet-Based Species-Tree
Inference despite Paralogy*, Mol. Biol. Evol. 37(11) (2020) 3292-3307,
[doi:10.1093/molbev/msaa139](https://doi.org/10.1093/molbev/msaa139), with its Supplementary
Material, as corrected by the corrigendum of Mol. Biol. Evol. 38(10) (2021) 4655,
[doi:10.1093/molbev/msab232](https://doi.org/10.1093/molbev/msab232) (E2). The paper has no public
TeX source: the audit was made against the published text (the corrected article and its PubMed
Central version, whose MathML gives the formulas) and the corrected supplement. Definition,
proposition, lemma, theorem and claim numbers are the paper's; equations `(S1)` to `(S9)` and
Algorithm 2 are the supplement's.

Status of the formalization:

- Every mathematical claim of the paper and of its supplement is stated and proved: Definitions 1 to
  8, the notation's facts on anchors and topologies, Propositions 1 to 3, Lemmas 1 to 4, Theorem 1
  (the dynamic program solves MLQST, exactly and on a set `X` of bipartitions), Theorem 2
  (statistical consistency under the GDL model of gene duplication and loss, also with the search
  space of Algorithm 2 and with partially correct rootings), Claims 1 to 3 (Claim 2 for gene trees in
  which every species has a gene, Section 9), the claims about
  Algorithms 1 and 2, the NP-hardness of MLQST, consistency under the multispecies coalescent in the
  absence of duplication, the dependence of the score on rooting and tagging, the Discussion's
  remark that Algorithm 1 can tag and root wrongly, and the examples of Figures 1 and 7.
- The GDL model is built as a probability distribution
  ([`AstralPro.GDLModel.hasSum_condLaw`](../../AstralPro/GDL/Law.lean#L657)): the birth-death process of Arvestad et al., defined
  through its first events, with the proof that it does not explode.
- The results the paper cites are proved (Section 2): ASTRAL's and the NP-hardness of MQSST in
  lean4-astral, and Kane and Tao's bound on partitioning clusters, which ASTRAL-III's running-time
  argument uses and Claim 3 cites, in lean4-astral-iii, with the value of its exponent in
  lean4-kane2017.
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library, and of
  the libraries it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The main results are restated in Mathlib's vocabulary in
  [`palomar/AstralPro/Challenge.lean`](../../palomar/AstralPro/Challenge.lean) and proved in
  [`palomar/AstralPro/Solution.lean`](../../palomar/AstralPro/Solution.lean); Comparator accepts the Solution under the Lean and NanoDa
  kernels.
- Every statement is formalized as the paper states it, except Claim 2, which is proved for gene
  trees in which every species has a gene (Section 9). Some are read precisely where the paper is
  informal (Section 6): MLQST over binary trees, Claim 2 as "both methods return the same trees",
  Proposition 2's "share an ancestral locus at the time of the speciation", and Definition 2's "the
  LCA of either `a` or `b` with either `c` or `d`".
- Every formal proof follows the paper's argument, except Theorem 2's, which adds the argument that
  no other tree is optimal, missing from the paper's proof (E5, Section 7). The steps that the proofs
  of Propositions 1 and 3, Lemmas 2 to 4 and Claim 1 leave unstated are proved along their lines (E6,
  E7, E9 to E11). The route check records the uses of results that the paper leaves implicit
  (Section 8).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: Figure 1's caption names the least common ancestors of the triples of its SQ as `u` or `v`; they are `u` and the root. E8: the first sentence of the proof of Lemma 1 is false as written; the proof does not use it. |
| Corrections made after publication | E2: the corrigendum corrects Definition 1 (the advance article also required the species outside a speciation node to be disjoint from those below it) and the supplement's proof of Proposition 1; the formalization follows the corrected texts. |
| Gaps | E5: Theorem 2's argument shows that the species tree attains the maximum score, not that it is the only tree that does. E6: Proposition 1's proof does not show that the genes of the second quartet lie below the anchor LCA. E7: Lemma 2's count leaves implicit the disjointness of `M₁, M₂, M₃` and the correspondence between quartets and configurations of species. E9: Lemma 3's uniqueness and equation (S5) of Lemma 4's proof need the link between "`P` can anchor `Q`" and "`P` implies the topology of `Q`", which is not argued. E10: Proposition 3's proof uses that the least common ancestor of `d` and the anchor LCA is a speciation. E11: Claim 1's sketch states that the classes of SQs stay the same without an argument. |
| Missing hypotheses | None: every statement of the paper is true as printed, under the readings of Section 6. |
| Redundant hypotheses | Claim 1 does not need `u` to be a node; Proposition 2's conclusion on loci holds for every node; Lemma 2 needs only disjoint parts (Section 5). |
| Use of cited results | Every cited result is used correctly; Lafond and Scornavacca state the NP-hardness of MQSST for binary gene trees, whose instances are instances of MLQST (Section 2). |
| Typos | E3: "`α_G(u_l) = α_G(u_l)`" for `α_G(u_l) = α_G(u_r)` in the description of Algorithm 1. E4: the supplement's running head gives the DOI `10.1093/molbev/mst012`. E12: the supplement's proof of Lemma 3 cites conditions "(ii)" and "(iii)" of Definition 7, whose conditions are numbered 1) and 2). E13: the supplement's sketch of Claim 3 attributes ASTRAL-III to "Mirarab et al., 2014". |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| A quartet tree displayed by a binary unrooted tree maps to exactly two of its nodes | Proof of Lemma 3: "there exist exactly two tripartitions `P¹` and `P²` in `P(S)` that imply a quartet topology that matches `Ω(G\|Q)`" | Mirarab et al. 2014, Supplement, Lemma 1 | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35), restated in lean4-astral-ii, which this repository requires through lean4-astral-iii, for every unrooted tree | lean4-astral's [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Tripartitions.lean#L168), which follows the source's argument |
| ASTRAL run exactly is statistically consistent under the multispecies coalescent | "Statistical Consistency": "ASTRAL-Pro is also statistically consistent in absence of duplication" | Mirarab et al. 2014, Theorem 2 | [`External.Mirarab2014.theorem2_exact`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/b59d821ca072f4f6a90497c02d399cd7c0b30f4f/AstralIII/External/Mirarab2014/Results.lean#L44), restated in lean4-astral-iii | lean4-astral's [`Astral.theorem2_exact`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Theorem2.lean#L300) |
| MQSST is NP-hard, on instances whose gene trees are binary | "Thus, like the MQSST, the MLQST is NP-hard (Lafond and Scornavacca 2019)" | M. Lafond, C. Scornavacca, Theor. Comput. Sci. 769 (2019) 1-17, Theorem 1, stated for binary input trees, as lean4-astral formalizes it | [`External.LafondScornavacca2019.mqsst_npHard_binary`](../../AstralPro/External/LafondScornavacca2019/NPHard.lean#L73) | lean4-astral's reduction from Cyclic Ordering (Lafond and Scornavacca's construction, its correctness, its computation in polynomial time, here with the number of species in unary) and Galil and Megiddo's NP-completeness of Cyclic Ordering, in lean4-complexity |
| The number of triples `(A₁, A₂, A)` of a finite family `𝒜` of sets with `A = A₁ ⊎ A₂` is at most `\|𝒜\|^{3/p}` | Claim 3: "by an argument that is identical to that provided for ASTRAL-III ... and follows from results of Kane and Tao (2017)" | D. Kane, T. Tao, Electron. J. Combin. 24(2) (2017) P2.31, Theorem 1, as C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, BMC Bioinformatics 19 (2018) 153 (ASTRAL-III) use it | [`External.ZhangEtAl2018.partitionBound`](../../AstralPro/External/ZhangEtAl2018/PartitionBound.lean#L34) | lean4-astral-iii's [`External.KaneTao2017.theorem1`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/b59d821ca072f4f6a90497c02d399cd7c0b30f4f/AstralIII/External/KaneTao2017/Theorem1.lean#L30): Kane and Tao's argument (Theorem 1 from their convolution estimate, proved by induction on the dimension), except their one-dimensional inequality, which lean4-astral-iii proves by another argument |
| `3/p < 1.73` for `p = log₃(27/4)` | Claim 3's exponent | Kane, Tao 2017 (through ASTRAL-III) | [`External.ZhangEtAl2018.three_div_p_lt`](../../AstralPro/External/ZhangEtAl2018/PartitionBound.lean#L40) | lean4-kane2017's [`Kane2017.three_div_p_bounds`](https://github.com/formal-phylogenetics/lean4-kane2017/blob/057a30e64855518c77f7f508cade7ebdd8273089/Kane2017/Section1/Theorem1.lean#L196), `3/p < 1.726` |

### The model of gene duplication and loss

Proposition 3 and Theorem 2 are about the GDL model, which the paper cites as Arvestad et al. (2009)
(J. ACM 56(2)). That article could not be read for this audit. The model is defined as Arvestad,
Berglund, Lagergren and Sennblad describe it in *Bayesian gene/species tree reconciliation and
orthology analysis using MCMC*, Bioinformatics 19 Suppl. 1 (2003) i7-i15 ("The probabilistic gene
evolution model"): along each edge of the species tree every gene lineage duplicates at rate `λ` and
is lost at rate `μ`; at a node each lineage splits into one copy for each child edge; the process
stops at the leaves of the species tree; the gene tree is pruned of the lineages that do not reach a
leaf of the species tree, and of its nodes of degree two. The process may start on an edge above the
root (their "general version"; length `0` gives the version they describe). The formalization
conditions the observed gene family on having a gene, which the 2003 description does not do. It defines the law of a history by its first event and proves that it sums to
`1` ([`AstralPro.GDLModel.hasSum_law`](../../AstralPro/GDL/Law.lean#L623)): the process does not explode, since the mass of the histories
with at most `n` nested duplications on an edge of length `t` misses `1` by at most `(2λt)ⁿ/n!`.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A binary unrooted tree is determined by its quartet trees | Theorem 2 (the step added for E5) | `Phylogenetics` (lean4-phylogenetics), through lean4-astral's [`Astral.score_lt_of_margin`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Theorem2.lean#L182) |
| Independent events: the probability that none of `k` independent families has no event is `(1 - p)ᵏ` | Theorem 2 | [`AstralPro.theorem2`](../../AstralPro/GDL/Theorem2.lean#L327), from the product formula of [`IsGDLSample`](../../palomar/AstralPro/Challenge.lean#L526) |
| Independent copies of a random history exist | Theorem 2's model | `MeasureTheory.Measure.infinitePi` (Mathlib), in [`AstralPro.exists_isGDLSample`](../../AstralPro/GDL/Law.lean#L679) |
| A rooted binary tree with `m` leaves has `m - 1` internal nodes, and a binary unrooted tree `2m - 3` edges | Claim 3, Algorithms 1 and 2 | [`Phylogenetics.counts_card_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Hierarchy/Counts.lean#L132), [`Phylogenetics.counts_card_unroot`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Hierarchy/Counts.lean#L216) (lean4-phylogenetics) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Mirarab et al. 2014, Lemma 1 of the supplement | Proof of Lemma 3 | Correct. |
| Mirarab et al. 2014, the dynamic program | Theorem 1: "the argument is identical to that of ASTRAL" | Correct: the argument uses only that the weight of a binary tree is the sum of the weights of its tripartitions, for a weight symmetric in its first two parts, which `w_pro` is. The formalization uses the root library's recursion for any such weight, proved correct by the argument for quartet weights ([`Phylogenetics.clusterValue_spec`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L1437), [`Phylogenetics.isClusterTraceback_of_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L1461)). |
| Mirarab et al. 2014, Theorem 2 | Consistency in the absence of duplication | Correct, for a binary species tree, as ASTRAL's theorem needs (the formalization of ASTRAL records that its Theorem 2 needs a binary species tree). |
| Lafond, Scornavacca 2019, Theorem 1 | NP-hardness of MLQST | Correct. They state the theorem for binary input trees ("we will focus on the particular case where the input trees are all binary"), on one common set of species, so with every node tagged a speciation their instances are instances of MLQST with the same objective (Claim 2's sketch). |
| Kane, Tao 2017, through ASTRAL-III | Claim 3 | Applied as ASTRAL-III does: the work of the recursion is bounded by the number of partition triples of `X* ∪ {S}`, and the bound gives `O(D\|X\|^{1.73})`. |
| Arvestad et al. 2009, the GDL model | Proposition 3, Theorem 2 | Used through its support (every gene tree it generates is reconciled with the species tree) and, for the step added for E5, through the positive probability of a family with no event. |
| Sayyari, Mirarab 2016 | Definition 8 | A definition, used as published; the paper claims no property of it. |

Citations that only give context: the methods compared in the experiments (DupTree, iGTP, MulRF,
ASTRAL-multi, STAG), the simulators and data sets, the work on orthology and reconciliation in the
Discussion, and the consistency results of Legried et al. (2020), Markin and Eulenstein (2020) and
Du et al. (2019), which the paper describes but does not use.

## 3. Errors and gaps in the paper

### E1. Figure 1's caption: "Because the LCAs of any three leaves (`u` or `v`) are speciation nodes, this quartet is a SQ"

The quartet is `scas1, sbay1 | smik1, scer1`. Its triples have the least common ancestors `u` (for
`sbay1, smik1, scer1`) and the root of the gene tree (for the three triples with `scas1`); `v` is
the least common ancestor of `smik1` and `scer1` only. Both `u` and the root are speciations, so the
quartet is an SQ, as the caption says. Proved: [`AstralPro.Figure1.lca_triples`](../../AstralPro/Examples/Figures.lean#L68); the caption's
other claims (the non-SQ, the class `scas*, sbay1 | smik1, scer1`, ten classes of which eight match,
score `8`) are proved by [`AstralPro.Figure1.sq_example`](../../AstralPro/Examples/Figures.lean#L59), [`AstralPro.Figure1.nonSQ_example`](../../AstralPro/Examples/Figures.lean#L76),
[`AstralPro.Figure1.equivalent_example`](../../AstralPro/Examples/Figures.lean#L85) and [`AstralPro.Figure1.score_example`](../../AstralPro/Examples/Figures.lean#L91).

### E2. Definition 1 and the proof of Proposition 1, corrected after publication

The corrigendum (Mol. Biol. Evol. 38(10) (2021) 4655): "In the originally published version of this
manuscript, there was an error in Definition 1 which affected the Proof of Proposition 1 in the
supplementary material." The advance article's Definition 1 allowed a speciation at `u` only if
`α_G(u₁)`, `α_G(u₂)` and `α_G(ℒ_G \ (ℒ_G(u₁) ∪ ℒ_G(u₂)))` are mutually exclusive; the correction
keeps only `α_G(u₁)` and `α_G(u₂)`, the condition that Algorithm 1 tags by. The corrected
Definition 1 is [`AstralPro.GeneTree.IsTagged`](../../AstralPro/Score/Defs.lean#L60), and Proposition 1 is proved from it.

### E3. Typo in "Tagging and Rooting Gene Trees"

"1) When `u` is duplication and `α_G(u_l) = α_G(u_l)`, we do not need to invoke any loss": read
`α_G(u_l) = α_G(u_r)`, as Algorithm 1 computes. [`AstralPro.tagCost_eq`](../../AstralPro/Algorithm/TagAndRoot.lean#L221) states the three scenarios.

### E4. Typo in the supplement's running head

The supplement's pages carry the DOI `10.1093/molbev/mst012`, which is not the article's.

### E5. Theorem 2: the argument gives an optimum, not the only one

The paper: "Since all quartets in every equivalence class of SQs match the species tree, the
per-locus quartet score will be maximized by the species tree. The following theorem follows." This
shows that the species tree attains the largest score on every sample (Proposition 3,
[`AstralPro.GDLModel.plScore_le`](../../AstralPro/GDL/Prop3.lean#L1282)). Statistical consistency needs more: that with probability tending
to `1` every other binary tree scores strictly less. Otherwise the solution of MLQST need not be the
species tree, and when the loss rate `μ` is positive, samples on which another tree ties with the
species tree (a single family with one gene, for instance) have positive probability. (When `μ = 0`
there are no ties: in every family, the genes reached by taking the left copy at each duplication form
a copy of the species tree with only speciations, on which every other binary tree misses a quartet.
This remark is not formalized.) The statement holds, and the formalization adds the missing step, a departure from the
paper's argument (Section 7)
([`AstralPro.theorem2`](../../AstralPro/GDL/Theorem2.lean#L327)): with probability tending to `1` some gene family has no duplication and no
loss (its probability is positive, [`AstralPro.GDLModel.law_quiet`](../../AstralPro/GDL/Law.lean#L668)); its gene tree is the species
tree itself, with one gene per species and only speciations, on which every other binary tree misses
a quartet of the species tree and so scores less (the reduction to MQSST, Claim 2's sketch). This is
the argument of DISCO's proof of its Theorem 1 (Willson et al., Syst. Biol. 2022): "almost surely a
gene tree topologically identical to the species tree topology T will appear", and then "any other
solution will disagree with T in at least one quartet". DISCO states the condition that the step
needs ("the true species tree has strictly positive probability of appearing as a gene tree") and
notes that ASTRAL-Pro's guarantee needs the same.

### E6. Proposition 1's proof: where the genes of the second quartet lie

The proof places the genes `ã, b̃, c̃, d̃` of the equivalent quartet `Q₂` by their species. In the
unbalanced case it uses, without stating it, that `ã, b̃, c̃` are below the anchor LCA `w`; in the balanced case it
concludes "`ã, b̃ ∈ L_G(w₁)`, `c̃, d̃ ∈ L_G(w₂)`" without showing that all four genes are below `w`.
Both hold. The anchor LCA of a quartet holds all its genes but at most one; in the unbalanced case
`d̃` is outside `u₁ ⊇ w` by the paper's species argument, so the other three are below `w`. In the
balanced case, if a gene `d''` of `Q₂` were outside `w`, `Q₂` would be unbalanced at `w`, and the
unbalanced case applied to `Q₂` would put no gene of the species of `d''` below `w`, while `Q₁` has
one there. Proved in [`AstralPro.GeneTree.quartets_equivalent`](../../AstralPro/Score/Quartets.lean#L859), from which [`AstralPro.GeneTree.prop1`](../../AstralPro/Score/Quartets.lean#L1012)
and [`AstralPro.GeneTree.lemma1`](../../AstralPro/Score/Quartets.lean#L1092) follow.

### E7. Lemma 2's count

The proof counts the species sets `α_G(Q)` of each configuration by products of binomial
coefficients ((S1), (S2)), and "with simple manipulations" rewrites the sum as formula (3). The
count of the distinct species sets `α_G(Q)` needs three facts that the proof does not state: the sets
`M₁ = α_G(w₁)`, `M₂ = α_G(w₂)` and `M₃` are pairwise disjoint (`w` is a speciation; a gene outside `w`
whose least common ancestor with `w` is a speciation has a species outside `α_G(w)`); every
configuration of species is `α_G(Q)` for some quartet `Q` mapped from left to `P` at `w`; and
distinct configurations give distinct species sets. All three hold, and the formula is right
([`AstralPro.GeneTree.lemma2`](../../AstralPro/Score/Lemma2.lean#L1181)).

### E8. Lemma 1's proof: its first sentence

A tripartition `P` "can anchor" a quartet `Q` when each of its parts meets `α_G(Q)` (the paper's
notation). The proof of Lemma 1 opens: "Note that `P` can anchor `Q₁` only iff any species tree that
includes `P` must match the gene tree topology for `Q₁`." As written this is false: if
`Ω(G|Q₁) = ab|cd`, the tripartition `{α(a), α(c)} | {α(b)} | {α(d)}` can anchor `Q₁`, and every
species tree with this node displays `α(a)α(c)|α(b)α(d)`. The proof does not use the sentence: its
points (i) to (iii) check the conditions of Definition 7 directly, and Lemma 1 holds
([`AstralPro.GeneTree.lemma1`](../../AstralPro/Score/Quartets.lean#L1092)).

### E9. Lemmas 3 and 4: "can anchor" and "implies the topology"

Definition 7 maps a class to `P` when, for each of its quartets `Q`, "1) `P` can anchor `Q`" and "2)
the leaves `a` and `b` under the anchor of `Q` that appears first in post-order traversal map to the
same side of `P`". Two steps of the supplement treat a node of `S` that satisfies these conditions as
one that implies the topology of `Q`:

- The proof of Lemma 3 shows that, of the two nodes `P¹`, `P²` of `S` that imply the topology of `Q`,
  exactly one satisfies condition 2). Uniqueness over all of `P(S)` also needs that no other node
  satisfies conditions 1) and 2): a node of `S` with `α(a), α(b)` in one part and `α(c)`, `α(d)` in
  the two others is one of `P¹`, `P²`. This holds, since such a node is a node of degree three of the
  subtree of `S` spanned by `α_G(Q)` (`block_structure` in the proof of
  [`AstralPro.GeneTree.lemma3`](../../AstralPro/Score/Lemmas.lean#L496)).
- Equation (S5) of Lemma 4's proof "follows from Lemma 1 and Lemma 3 that together establish that each
  equivalence class of quartets maps to exactly one `P`". It also needs the converse inclusion: an SQ
  mapped from left to a node of `S` matches `S`. This holds for the same reason
  ([`AstralPro.GeneTree.matches_of_mapsLeft`](../../AstralPro/Score/Lemmas.lean#L595)).

Both results hold as stated.

### E10. Proposition 3's proof: the node of the least common ancestor of `d` and `w_G`

In the unbalanced case, the proof argues: "Since `d` is not under `w_G`, `α_G(d)` and `w_S` are
under different children of the species tree node to which the LCA of `d` and `w_G` corresponds."
This needs the least common ancestor of `d` and `w_G` to be a speciation: under a duplication both
children descend from the same branch of `S`. It is one, since it is the least common ancestor of the
triple `a, c, d` of the SQ. Proved in
[`AstralPro.prop3_of_isReconciled`](../../AstralPro/GDL/Prop3.lean#L328).

### E11. Claim 1's proof sketch: the classes of SQs stay the same

The supplement's "Proof sketch of Claim 1" "observe[s] that the equivalence classes of quartets in all partially-correctly-rooted
trees stay the same". The argument it needs: the rerooted tree is a tagged tree, with its new root a
speciation, since every node on the path is a speciation and so the species on the two sides of each
new node are disjoint; the SQs are the same, since a least common ancestor changes only for a set of
genes that meets two of the regions cut out by the path, and is then a speciation in both rootings;
and two SQs on the same species have the same anchor LCA in one rooting exactly when they do in the
other. Proved in [`AstralPro.GeneTree.claim1_classes`](../../AstralPro/Rooting/Claim1.lean#L974), from which [`AstralPro.GeneTree.claim1_general`](../../AstralPro/Rooting/Claim1.lean#L1011) and
[`AstralPro.GeneTree.claim1`](../../AstralPro/Rooting/Claim1.lean#L1021) follow (the module's docstring gives the argument).

### E12. Numbering of Definition 7's conditions in the proof of Lemma 3

The supplement's proof of Lemma 3 refers to "condition (ii) of Definition 7" and "condition (iii) of
Definition 7"; the published Definition 7 numbers its conditions 1) ("`P` can anchor `Q`") and 2)
(the leaves under the first anchor map to the same side of `P`). The supplement's proof of Lemma 1
numbers its points (i) to (iii), the first being the shared anchor LCA.

### E13. Citation of ASTRAL-III in the sketch of Claim 3

"by an argument that is identical to that provided for ASTRAL-III (Mirarab et al., 2014)": ASTRAL-III
is Zhang, Rabiee, Sayyari, Mirarab, BMC Bioinformatics 19 (2018) 153, in the paper's references.

## 4. Missing hypotheses

None. Every statement of the paper is true as printed, under the readings of Section 6.

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Claim 1 | that `u` is a node: the rerooting keeps the score whenever the nodes above the new root's branch are speciations | [`AstralPro.GeneTree.claim1`](../../AstralPro/Rooting/Claim1.lean#L1021) drops it; the Challenge keeps it |
| Proposition 2 | that the quartet is an SQ, for the conclusion on loci: the loci of the genes below any node `w` descend from the locus of `w` | [`AstralPro.GeneTree.quartets_locusAncestor`](../../AstralPro/Score/Loci.lean#L47); the SQ hypothesis gives the count of three or four genes |
| Lemma 2 | that the parts of `P` cover the species and are nonempty: the count needs only that they are disjoint | kept in [`AstralPro.IsTripartition`](../../AstralPro/Score/Lemma2.lean#L24), as the paper states it |

## 6. How the formalization reads the paper

- **Trees.** A gene tree is a rooted binary tree on its genes `Fin m`, given by its clusters, with
  the species of each gene, the input's orientation (the left child of each node) and its tags
  ([`AstralPro.GeneTree`](../../AstralPro/Score/Defs.lean#L45), [`AstralPro.GeneTree.IsTagged`](../../AstralPro/Score/Defs.lean#L60)). A species tree is an unrooted binary
  tree on the species, given by the sides of its splits, as in the formalization of ASTRAL; its nodes
  `P(S)` are its tripartitions ([`Astral.vertices`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Tripartitions.lean#L42)).
- **Anchors and topologies.** The anchors of a quartet `Q` are the nodes both of whose children meet
  `Q` and that do not hold `Q`: the nodes of degree three of the subtree spanned by `Q`
  ([`AstralPro.GeneTree.card_anchors`](../../AstralPro/Score/Quartets.lean#L605), [`AstralPro.GeneTree.topologies`](../../AstralPro/Score/Quartets.lean#L626)).
- **Definition 2's second form.** "the LCA of either `a` or `b` with either `c` or `d` is tagged as
  speciation" is read "for every choice": with "for some choice" the equivalence fails (on
  `(((a, b), c), d)` with `lca(a, c)` a speciation and the root a duplication)
  ([`AstralPro.GeneTree.isSQ_iff`](../../AstralPro/Score/Quartets.lean#L747)). The paper does not prove the equivalence of the two forms. One direction holds in every rooted
  tree: the least common ancestor of a triple is that of one of its cross pairs, since two least
  common ancestors that share a gene are nested; the other direction uses the topology.
- **`Ω(G|Q) ≅ S|α_G(Q)`** is the equality of the sides of the two unrooted trees on the four species
  ([`AstralPro.GeneTree.Matches`](../../AstralPro/Score/Defs.lean#L139)); Proposition 1's isomorphism is the equality of the rooted trees on
  species, which is stronger than unrooted isomorphism and is what the proof shows.
- **The score and MLQST.** `q(S, G)` counts the pairs `(α_G(Q), ψ_G(Q))` of the matching SQs
  ([`AstralPro.GeneTree.plScore`](../../AstralPro/Score/Defs.lean#L148)). MLQST is read over binary species trees, as the dynamic program
  returns them ([`AstralPro.IsMLQSTOptimal`](../../AstralPro/Score/Defs.lean#L162)); over all unrooted trees the returned trees are also
  optimal ([`AstralPro.theorem1_all_trees`](../../AstralPro/Algorithm/Theorem1.lean#L234)), since a binary refinement scores at least as much.
- **Definition 7.** The anchor "that appears first in a postorder traversal" is defined with the
  input's orientation ([`AstralPro.GeneTree.PostBefore`](../../AstralPro/Score/Defs.lean#L189)): a postorder traversal visits a node after its
  descendants and the left subtree before the right one, so of two nested anchors the lower comes
  first, and of two disjoint ones the one in the left subtree of their least common ancestor; the
  genes of `Q` below the first anchor form a cherry of `Ω(G|Q)`. Definition 7 maps a class ("for each
  quartet `Q` in the equivalence class"); [`AstralPro.GeneTree.MapsLeft`](../../AstralPro/Score/Defs.lean#L198) maps a quartet, and Lemma 1
  makes the two agree. `M_w` takes `w₁` and `w₂` as the left and right children.
- **Implicit hypotheses.** Definition 4's equivalence is a relation on SQs, so Lemma 1 takes `Q₂`, and
  Lemma 3 takes `Q`, to be an SQ; Lemmas 3 and 4 take the species tree binary, as the paper's
  `P(S)` is the set of nodes of a binary tree.
- **Lemma 2** counts the species sets `α_G(Q)`, which is what `|{α_G(Q) : Q ⊆ ℒ_G, Q →^w P}|` says.
- **`w_pro` of a node of the species tree** is the average over the six orderings of its parts
  ([`AstralPro.wProNode`](../../AstralPro/Score/Defs.lean#L245)); `w_pro` does not depend on the ordering ([`AstralPro.wPro_perm`](../../AstralPro/Score/Lemmas.lean#L722)).
- **The dynamic program.** ASTRAL's recursion (2) with any weight of tripartitions, lean4-phylogenetics's
  recursion over allowed clusters ([`Phylogenetics.clusterValue`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L1238), with its backtracking
  [`Phylogenetics.IsClusterTraceback`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/AstralDP.lean#L1282)); ASTRAL-Pro's output is any tree that backtracking can produce, whatever the
  rule for breaking ties ([`AstralPro.IsProOutput`](../../AstralPro/Algorithm/Theorem1.lean#L31)), as in the formalization of ASTRAL.
- **Claim 2.** "The tree returned by ASTRAL-Pro is the same as the one returned by ASTRAL" is read
  as: the two methods, on the same `X`, can return exactly the same trees ([`AstralPro.claim2`](../../AstralPro/Algorithm/Claim2.lean#L414)), since
  each chooses among the optimal trees by a rule that the paper leaves open. The comparison with
  ASTRAL as lean4-astral formalizes it needs every species to have a gene; with missing species the
  two objectives agree ([`AstralPro.plScore_eq_quartets`](../../AstralPro/Algorithm/Claim2.lean#L127)).
- **Proposition 2.** The loci are given by a locus history consistent with the tags
  ([`AstralPro.GeneTree.IsLocusHistory`](../../AstralPro/Score/Loci.lean#L31)); "the leaves below `w` share an ancestral locus at the time
  of the speciation event corresponding to `w`" is read "their loci descend from the locus of `w`".
- **Running times** are counts of the operations that the arguments charge, with no machine model, as
  in the formalization of ASTRAL: per rooting of Algorithm 1, the sizes of the species sets compared
  at each node ([`AstralPro.tag_operations_le`](../../AstralPro/Algorithm/TagAndRoot.lean#L281), at most `m²`; over the rootings at most `2m³`); for
  Claim 3, one evaluation of `QI_pro` per allowed tripartition and unique speciation tripartition
  ([`AstralPro.proOperations`](../../AstralPro/Algorithm/RunningTime.lean#L79)).
- **Algorithm 2.** Its set part `F` and its multiset part are defined; its random choices are
  arbitrary, and ASTRAL-III's methods for `X` give any set of bipartitions ([`AstralPro.buildX`](../../AstralPro/Algorithm/SearchSpace.lean#L91)). The tree
  completion is any map whose values are binary trees on all the species, for the size of `X`
  ([`AstralPro.card_buildX_le`](../../AstralPro/Algorithm/SearchSpace.lean#L508), Claim 3), and that leaves a binary tree on all the species unchanged,
  for consistency ([`AstralPro.theorem2_buildX`](../../AstralPro/GDL/Theorem2.lean#L358)); a completion that adds the missing species to a
  binary tree, and returns a fixed binary tree on all the species on any other input, has both
  properties. The statements hold for all such choices.
- **The GDL model** (Section 2): a rooted binary species tree with positive edge lengths and an
  orientation, an optional edge above the root, rates `λ, μ ≥ 0`; the observed gene tree of a history
  is correctly rooted and tagged ([`AstralProChallenge.GDLModel.observed`](../../palomar/AstralPro/Challenge.lean#L504)); gene families are conditioned on
  having a gene (Section 2). Statistical consistency: the probability that the unrooted species tree is the only
  optimal solution, or that ASTRAL-Pro returns it, tends to `1` with the number of families.
- **The NP-hardness** is that of the decision version of MLQST, on instances given as data and
  encoded in binary ([`AstralPro.mlqst`](../../AstralPro/Hardness.lean#L66)), with polynomial time on multi-tape Turing machines and the
  NP-hardness of the CSLib frontier library, as for MQSST in the formalization of ASTRAL. The reduction starts from Lafond and Scornavacca's instances of MQSST, whose gene trees are
  binary, as their theorem states; [`Astral.mqsst`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/NPHard.lean#L54) also accepts gene trees that are not binary, which
  are not inputs of MLQST. A rooted gene tree lists one gene for each species, so the reduction reads
  the number of species in unary, as Lafond and Scornavacca's construction writes it: with the
  number in binary, an instance whose gene trees are not trees on all the species could be short and
  give rooted gene trees with exponentially many genes.
- **Definition 8** (local posterior probability) is defined, with the beta functions as integrals; the
  paper states no property of it. For a positive Yule parameter and nonnegative quartet counts it is
  the local posterior probability of Sayyari and Mirarab (2016) as lean4-phylo-astral states it
  ([`localPP_eq_sayyariMirarab2016`](../../AstralPro/LocalPP.lean#L88), from [`External.SayyariMirarab2016.localPP`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/External/SayyariMirarab2016/LocalPP.lean#L108)), since Euler's
  integral is Mathlib's beta function for positive arguments ([`betaFn_eq_beta`](../../AstralPro/LocalPP.lean#L66)).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 2 ([`AstralPro.theorem2`](../../AstralPro/GDL/Theorem2.lean#L327)) | Every SQ matches the species tree (Proposition 3), so the species tree maximizes the score | Also: with probability tending to `1` some family has no duplication and no loss; its gene tree is the species tree with one gene per species and only speciations, on which every other binary tree scores less (Claim 2's reduction to MQSST). This is the argument of DISCO's proof of its Theorem 1 | The paper's argument gives an optimum on every sample, and when `μ > 0` samples with ties have positive probability, so it cannot give the uniqueness that consistency needs; the added step keeps the paper's argument and supplies what it lacks | E5 |

Every other formal proof follows the paper's argument; the steps that the paper leaves unstated (E6,
E7, E9 to E11) are proved along its lines.

## 8. What each result depends on

From [`scripts/Audit.lean`](../../scripts/Audit.lean): the results that use a result from prior work. The others use none.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Lemma 3 | [`AstralPro.GeneTree.lemma3`](../../AstralPro/Score/Lemmas.lean#L496) | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35) |
| Lemma 4 | [`AstralPro.lemma4`](../../AstralPro/Score/Lemmas.lean#L749) | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35) |
| Theorem 1, and on `X` and over all trees | [`AstralPro.theorem1`](../../AstralPro/Algorithm/Theorem1.lean#L206), [`AstralPro.theorem1_restricted`](../../AstralPro/Algorithm/Theorem1.lean#L225), [`AstralPro.theorem1_all_trees`](../../AstralPro/Algorithm/Theorem1.lean#L234) | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35) |
| Claim 1, outputs | [`AstralPro.claim1_outputs`](../../AstralPro/Rooting/Outputs.lean#L60) | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35) |
| Claim 2 | [`AstralPro.claim2`](../../AstralPro/Algorithm/Claim2.lean#L414) | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35) |
| Claim 3, and with Algorithm 2 | [`AstralPro.claim3`](../../AstralPro/Algorithm/RunningTime.lean#L91), [`AstralPro.claim3_buildX`](../../AstralPro/Algorithm/RunningTime.lean#L135) | [`External.ZhangEtAl2018.partitionBound`](../../AstralPro/External/ZhangEtAl2018/PartitionBound.lean#L34), [`External.ZhangEtAl2018.three_div_p_lt`](../../AstralPro/External/ZhangEtAl2018/PartitionBound.lean#L40) |
| NP-hardness | [`AstralPro.mlqst_npHard`](../../AstralPro/Hardness.lean#L253) | [`External.LafondScornavacca2019.mqsst_npHard_binary`](../../AstralPro/External/LafondScornavacca2019/NPHard.lean#L73) |
| Consistency under the MSC | [`AstralPro.consistent_msc`](../../AstralPro/Consistency/MSC.lean#L98) | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35), [`External.Mirarab2014.theorem2_exact`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/b59d821ca072f4f6a90497c02d399cd7c0b30f4f/AstralIII/External/Mirarab2014/Results.lean#L44) |
| Theorem 2, ASTRAL-Pro's output | [`AstralPro.theorem2_returns`](../../AstralPro/GDL/Theorem2.lean#L338), [`AstralPro.theorem2_buildX`](../../AstralPro/GDL/Theorem2.lean#L358), [`AstralPro.theorem2_partial_root`](../../AstralPro/GDL/Theorem2.lean#L423) | [`External.Mirarab2014.lemma1`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L35) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py), against
[`docs/AstralPro/paper_routes.tsv`](paper_routes.tsv)) finds that every proof uses the results that
the paper's proof cites, except the differences recorded with their reasons in
[`docs/AstralPro/route_differences.tsv`](route_differences.tsv): uses of the notation's facts on
anchors and topologies, which the proofs take for granted; Lemma 1's use of the placement lemma of
Proposition 1's proof rather than its statement; the uses, by Proposition 2 and Lemma 4, of facts
that the proof of Proposition 1 and Figure 7's caption state; the step added for E5; Claim 1's
passage from the classes to the outputs through the score; and the uses of Theorem 1 and of the
restricted problem that the consistency statements leave implicit.

## 9. Not formalized

- The experiments (simulated data sets S25 and S100, the plant and fungal data sets), the running
  times measured, and the implementation ("we used memoization to reduce this time to quadratic
  (details omitted)", the multithreaded code), which are not mathematical claims.
- The suggestion that the linear algorithm of Scornavacca et al. (2011) "could also be adapted".
- Claim 2 for gene trees with missing species: the formalization of ASTRAL that this repository
  requires takes gene trees on all the species, so "the same tree as ASTRAL" is proved when every
  species has a gene ([`AstralPro.claim2`](../../AstralPro/Algorithm/Claim2.lean#L414)); with missing species, the two objectives are proved equal
  ([`AstralPro.plScore_eq_quartets`](../../AstralPro/Algorithm/Claim2.lean#L127)).

Every other claim of the paper is formalized. The paper's conjectures are in Section 11.

## 10. The paper in the literature

Searched on 2026-12-06: the papers of the collection's catalogs and their files, the catalogue of
open questions of the collection, Crossref, Europe PMC, the bioRxiv and arXiv metadata services,
GitHub, and web searches; bioRxiv full texts could not be fetched.

### Before the paper

- ASTRAL (Mirarab et al., Bioinformatics 2014) solves MQSST by the dynamic program that ASTRAL-Pro
  reuses with a new weight; ASTRAL-III (Zhang et al., BMC Bioinformatics 2018) builds the search space
  `X` and bounds the running time; ASTRAL-multi (Rabiee et al., Mol. Phylogenet. Evol. 2019) treats
  gene copies as alleles. Their results that ASTRAL-Pro uses are in Section 2.
- Gene tree parsimony (DupTree, iGTP) and the multi-labeled Robinson-Foulds distance (MulRF) are the
  summary methods for multi-copy gene trees that the paper compares with.
- Legried, Molloy, Warnow, Roch (RECOMB 2020; J. Comput. Biol. 28(5) (2021)) prove that the unrooted
  species tree is identifiable under GDL and that ASTRAL run on one random copy per species, or with
  copies treated as alleles (ASTRAL-multi), is statistically consistent under GDL.
- Du, Hahn, Nakhleh (bioRxiv preprint, published as Yan et al., Syst. Biol. 2022), cited by the paper
  for the finding that sampling one random copy per species works well in practice.

### Concurrent work

- Markin and Eulenstein (arXiv 2020-04; Bioinformatics 37(22) (2021)) prove that quartet methods on
  one random copy per species, and ASTRAL-multi, are statistically consistent under DLCoal, which
  combines duplication, loss and incomplete lineage sorting. The journal version of ASTRAL-Pro cites
  the preprint.
- Molloy and Warnow (bioRxiv 2019-11; Bioinformatics 36 Suppl. 1 (2020), FastMulRFS) prove
  FastMulRFS consistent under generic duplication and loss models when no adversarial duplication and
  loss occurs, and note of ASTRAL-Pro's preprint
  that its consistency assumes correctly rooted and tagged gene trees, "an assumption that is not made
  for ASTRAL-multi".
- Hill, Legried, Roch (arXiv 2020-07; Ann. Appl. Probab. 32(6) (2022)) bound the sample complexity of
  quartet methods under DLCoal; they do not treat ASTRAL-Pro.

### Since the paper

- The corrigendum of 2021 (E2).
- ASTRAL-Pro 2 (Zhang, Mirarab, Bioinformatics 38(21) (2022)) keeps the per-locus score and changes
  the search; it resolves polytomies at random and tags the new nodes as duplications. ASTER (Zhang,
  Nielsen, Mirarab, Mol. Biol. Evol. 42(8) (2025)) introduces ASTRAL-Pro 3, with branch lengths from
  CASTLES-Pro, and notes that no scalable algorithm weights quartets of multi-copy gene trees. Neither
  proves a new statement about the per-locus score.
- DISCO (Willson et al., Syst. Biol. 71(3) (2022)) decomposes multi-copy gene trees into single-copy
  trees after ASTRAL-Pro's rooting and tagging. Its Theorem 1 states the condition that Theorem 2's
  argument needs (E5), and it argues that correct tagging fails with positive probability under GDL:
  a single-copy gene tree that differs from the species tree gets no duplication. The formalization's
  [`AstralPro.tagging_can_fail`](../../AstralPro/GDL/Prop3.lean#L1324) and [`AstralPro.rooting_can_fail`](../../AstralPro/GDL/Rooting.lean#L195) give examples of wrong tags and
  wrong roots of positive probability.
- Reviews and comparisons:
  - Willson, Roddur, Warnow (AlCoB 2021) and Molloy, Warnow (2023) describe ASTRAL-Pro's guarantee
    as consistency under GDL for correctly rooted and tagged gene trees.
  - Yan et al. (Syst. Biol. 2022) state that ASTRAL-Pro is consistent under the multispecies
    coalescent and "conjectured to be statistically consistent under the DLCoal model".
  - Mirarab, Nakhleh, Warnow (Annu. Rev. Ecol. Evol. Syst. 2021) say that quartet methods "may be
    statistically consistent under other combinations" of causes of discordance.
- Parsons, Liu, Dua, Markin, Molloy (bioRxiv, preprint): the first version (2026-01) claimed in its
  abstract that an exclusion-only variant of ASTRAL-Pro's objective is consistent under DLCoal for
  correctly rooted and tagged gene trees; the second version (2026-04) states it as a conjecture,
  proves partial lemmas, gives a lineage-swapping case that blocks the argument, and calls the
  question open.
- No counterexample to a result of the paper, and no separate proof of the NP-hardness of MLQST, was
  found.

### Formalizations

No formalization of ASTRAL-Pro, of quartet methods under duplication and loss, or of a birth-death
model of gene families was found outside this collection. In the collection, lean4-astral formalizes
ASTRAL (which this repository requires), and lean4-ectoblob formalizes the identifiability theorem of
Legried et al. (2021) under GDL, with the per-edge law of the process left abstract.

## 11. What's next

### Open directions

- **Consistency with imperfect rooting and tagging.** The paper conjectures that ASTRAL-Pro is
  consistent under GDL "even when gene trees are imperfectly rooted and tagged". The formalization
  proves consistency with rootings moved along speciations ([`AstralPro.theorem2_partial_root`](../../AstralPro/GDL/Theorem2.lean#L423)), and
  that Algorithm 1's tags and roots can be wrong with positive probability in some models. The aim: consistency when the
  gene trees are rooted and tagged by Algorithm 1. What stands in the way: a wrong tag changes which
  quartets count, so the score of a gene tree is not bounded by that of the species tree on every
  sample; the argument would have to show that the errors are rare enough, or balanced.
- **Sample complexity under GDL.** Theorem 2's argument rests on a family with no event, whose
  probability decreases exponentially with the total length of the species tree. With correct tags
  every class of SQs matches the species tree, so the solution of MLQST is the species tree as soon as
  the families' classes include a representative quartet of each internal edge in the sense of
  Erdős, Steel, Székely and Warnow (Random Struct. Algorithms 14 (1999), Lemma 2), which define the
  tree; a bound on the number of families follows by a union bound over the edges, in terms of the
  probability that a family has a class on such a quartet. One quartet around each edge does not
  suffice (their Section 4.2).
- **Consistency under DLCoal.** Open (the paper; Parsons et al. leave it open). The GDL model here
  has no coalescence; a formal DLCoal model would combine it with the multispecies coalescent of the
  collection's root library on each locus.
- **Quartet weighting and multifurcating gene trees** (the paper's Discussion, ASTER). ASTRAL-Pro 2
  resolves polytomies at random and tags the new nodes as duplications, which drops the quartets whose
  topology a polytomy fixes (two genes below one of its children and one below each of two others).
  Open: a per-locus score for gene trees with polytomies that keeps them, and its computation by the
  dynamic program.

### Simpler proofs

- Proposition 3's reconciliation: the map sending a node of the gene tree to the least common
  ancestor in the species tree of its species is already a reconciliation with the true tags, since
  a speciation's two sides have their species in the two children of its node; this avoids locating
  each event of the history. Not checked in Lean; the formalization follows the paper's event map.

### The formalization

- The GDL model ([`AstralPro.Defs`](../../AstralPro/Defs.lean), [`AstralPro/GDL/`](../../AstralPro/GDL)), with its proof that it is a probability
  distribution and that its observed gene trees are reconciled with the species tree, is a foundation
  that other papers of the hub need (Legried et al. 2021 under GDL, ASTRAL-Pro 2): it belongs in the
  hub's library, `PhyloSpeciesTree`.
