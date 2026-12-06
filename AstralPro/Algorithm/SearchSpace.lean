module

public import AstralPro.Algorithm.Theorem1

/-!
# Algorithm 2: the search space `X`

Zhang et al. 2020, "Search Space" and the supplement's Algorithm 2. `SampleFull` splits the genes of a
gene tree below its highest duplications, keeping the genes to the left of each highest duplication on
one side and those to its right on the other, until each part has one gene per species; its set part
`F` is the trees on species of the parts (`sampleFull`). `BuildX` adds to the bipartitions that
ASTRAL-III's methods build from a sample of these trees the bipartitions of the trees of `F`,
completed by ASTRAL-III's tree completion (`buildX`).

The randomized parts of Algorithm 2 (the multiset `I`, `SampleExtra`) only feed ASTRAL-III's methods,
which this paper does not specify: their output is any set `𝒳₃` of bipartitions, and the completion is
any map that leaves a tree on all the species unchanged. The statements hold for all of them.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

variable (G : GeneTree X)

/-- The nodes of `G_A`, the tree `G` restricted to the genes `A` with its nodes of degree two removed:
the internal nodes of `G` both of whose children meet `A`. -/
def restrictNodes (A : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  G.internal.filter fun U => ∀ C ∈ childClusters G.clusters U, (C ∩ A).Nonempty

/-- The highest ancestors in `G_A` of the gene `a` tagged as duplications: the maximal duplication
nodes of `G_A` above `a` (at most one). -/
def highestDups (A : Finset (Fin G.m)) (a : Fin G.m) : Finset (Finset (Fin G.m)) :=
  (G.restrictNodes A).filter fun U => a ∈ U ∧ G.spec U = false ∧
    ∀ V ∈ G.restrictNodes A, a ∈ V → G.spec V = false → V ⊆ U

/-- `A_l`: the genes of `A` with no duplication above them in `G_A`, or to the left of the highest
one. -/
def leftPart (A : Finset (Fin G.m)) : Finset (Fin G.m) :=
  A.filter fun a => ∀ p ∈ G.highestDups A a, a ∈ G.left p

/-- `A_r`: the genes of `A` with no duplication above them in `G_A`, or to the right of the highest
one. -/
def rightPart (A : Finset (Fin G.m)) : Finset (Fin G.m) :=
  A.filter fun a => ∀ p ∈ G.highestDups A a, a ∈ G.right p

/-- The set part of `SampleFull(G, A, c)`: `{Ω(G|A)}` when the genes of `A` are in distinct species,
and otherwise the union of the sets for `A_l` and `A_r`. -/
def sampleFull (A : Finset (Fin G.m)) : Finset (Finset (Finset X)) :=
  if #(G.species A) = #A then {G.speciesClusters A}
  else if #(G.leftPart A) < #A ∧ #(G.rightPart A) < #A then
    sampleFull (G.leftPart A) ∪ sampleFull (G.rightPart A)
  else ∅
termination_by #A
decreasing_by all_goals omega

/-- The duplication nodes of `G`. -/
def dups : Finset (Finset (Fin G.m)) := G.internal.filter fun U => G.spec U = false

end GeneTree

/-- `BuildX`: the bipartitions `𝒳₃` that ASTRAL-III's methods build, with the bipartitions of the trees
of `F`, each completed to a rooted tree on all the species by `complete`. -/
def buildX {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳₃ : Finset (Finset (Finset X)))
    (complete : Finset (Finset X) → Finset (Finset X)) : Finset (Finset (Finset X)) :=
  𝒳₃ ∪ univ.biUnion fun i =>
    ((𝒢 i).sampleFull univ).biUnion fun t =>
      ((unroot (complete t)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty).image Astral.bipartition

namespace GeneTree

variable {G : GeneTree X}

/-- **`SampleFull` terminates on tagged trees** and its trees are single-copy: every tree of `F` is the
tree on species of a set of genes in distinct species. -/
theorem sampleFull_spec (hG : G.IsTagged) {A : Finset (Fin G.m)} {t : Finset (Finset X)}
    (ht : t ∈ G.sampleFull A) :
    ∃ B ⊆ A, B.Nonempty ∧ #(G.species B) = #B ∧ t = G.speciesClusters B := by
  sorry

/-- **The size of `F`** (`alg2:F`). `SampleFull` produces at most one more tree than `G` has
duplication nodes. -/
theorem card_sampleFull_le (hG : G.IsTagged) : #(G.sampleFull univ) ≤ #G.dups + 1 := by
  sorry

/-- A tree with no duplication and one gene in each species: `F` is the tree itself. -/
theorem sampleFull_of_dups_eq_empty (hG : G.IsTagged) (hd : G.dups = ∅)
    (hb : Function.Bijective G.label) :
    G.sampleFull univ = {G.clusters.image G.species} := by
  sorry

end GeneTree

/-- **The size of `X`** (`alg2:poly`). The bipartitions of `X` beyond those of ASTRAL-III's methods
number at most `2n` per tree of `F`, so at most `2n` times the number of genes of all the gene trees. -/
theorem card_buildX_le {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (𝒳₃ : Finset (Finset (Finset X))) (complete : Finset (Finset X) → Finset (Finset X))
    (hc : ∀ t, IsBinaryHierarchy (complete t)) :
    #(buildX 𝒢 𝒳₃ complete) ≤ #𝒳₃ + 2 * Fintype.card X * ∑ i, (𝒢 i).m := by
  sorry

end AstralPro
