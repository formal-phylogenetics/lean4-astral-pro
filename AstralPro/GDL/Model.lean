module

public import AstralPro.Score.Defs

/-!
# The GDL model: gene duplication and loss on a species tree

The birth–death model of gene families of Arvestad, Lagergren and Sennblad, which Zhang et al. 2020
cite as Arvestad et al. (2009) and call GDL. Its description in L. Arvestad, A.-C. Berglund,
J. Lagergren, B. Sennblad, *Bayesian gene/species tree reconciliation and orthology analysis using
MCMC*, Bioinformatics 19 Suppl. 1 (2003), i7–i15, section "The probabilistic gene evolution model":
a gene tree evolves inside a rooted species tree; along each edge every gene lineage, independently,
duplicates at rate `λ` and is lost at rate `μ` (a linear birth–death process); at a node of the
species tree each lineage splits into two copies, one evolving down the left child edge and one down
the right; at the leaves the process stops. The gene tree is then pruned of the lineages with no
descendant at the leaves, and its nodes of degree two are removed; each gene is labelled by its
species. In the general version, a part of the gene tree evolves before the speciation at the root,
on an edge above it (`GDLModel.top`; length `0` gives the version they describe in detail).

## Representation

* `History`: what happens to one lineage entering an edge of the species tree: it is lost, it
  duplicates into two lineages that go on along the rest of the edge, or it reaches the lower end of
  the edge, a speciation (two lineages, down the left and the right child edges) or a leaf (a gene
  of that species).
* `GDLModel.edgeProb A t h`: the probability that a lineage at time `t` before the lower end of the
  edge above the cluster `A` has the history `h`, by conditioning on its first event: no event before
  the end of the edge with probability `e^{-(λ+μ)t}`, otherwise a first event at time `s` with density
  `(λ + μ) e^{-(λ+μ)s}`, a duplication with probability `λ/(λ+μ)`. The model's law is
  `GDLModel.law h = edgeProb S top h`.
* The observed gene tree of a history (`GDLModel.observed`) is the tree of its surviving genes, its
  internal nodes the events with surviving genes on both sides, tagged by their kind (a duplication
  or a speciation), rooted at the topmost such event: correctly rooted and tagged.
* The method's input is an observed gene family: the model is conditioned on at least one surviving
  gene (`GDLModel.condLaw`).

The definitions are those of the Challenge (`AstralPro.Defs`): `GDLModel`, `History`,
`GDLModel.edgeProb`, `GDLModel.law`, `GDLModel.genes`, `GDLModel.condLaw`, `GDLModel.observed`,
`GDLModel.quiet`, `IsGDLSample`, `gdlGeneTrees`. Arvestad et al.'s 2009 article in J. ACM, which Zhang
et al. cite, was not available to check this description against.
-/

@[expose] public noncomputable section

namespace AstralPro

/-- The parameters of the GDL model: a rooted binary species tree with positive edge lengths and an
orientation, the length of the edge above its root, and the duplication and loss rates. -/
abbrev GDLModel (X : Type*) [Fintype X] [DecidableEq X] := AstralProChallenge.GDLModel X

/-- What happens to a lineage entering an edge of the species tree: it is lost, it duplicates, or it
reaches the speciation or the leaf at the lower end of the edge. -/
abbrev History := AstralProChallenge.History

/-- The observed gene tree of the history `h` (`GDLModel.observed`), as a gene tree of the library. -/
def GDLModel.obs {X : Type*} [Fintype X] [DecidableEq X] (M : GDLModel X) (h : History) :
    GeneTree X :=
  M.observed h

/-- The input of the method after `k` gene families (`gdlGeneTrees`), as gene trees of the library. -/
def gdlTrees {X : Type*} [Fintype X] [DecidableEq X] (M : GDLModel X) {Ω : Type*}
    (H : ℕ → Ω → History) (k : ℕ) (ω : Ω) : Fin k → GeneTree X :=
  fun i => M.obs (H i ω)

end AstralPro
