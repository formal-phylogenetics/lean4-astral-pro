module

public import AstralPro.Rooting.Claim1

/-!
# Algorithm 1: tagging and rooting gene trees

Zhang et al. 2020, "Tagging and Rooting Gene Trees" and Algorithm 1. `TAG(u)` tags a node as a
speciation when the species below its two children are disjoint, and as a duplication otherwise, and
adds to the score of `u` the number of duplications and losses that the node needs, letting
incomplete lineage sorting explain the rest: one duplication when its children have the same species
(scenario 1), and one more loss when the species of one child contain those of the other (scenario
2), two more otherwise (scenario 3). `TAGANDROOT` roots the unrooted gene tree on an edge whose
rooting has the smallest score.

The rooted trees are given by their clusters on the genes `L`, with the species map `α : L → X`; an
unrooted tree by the sides of its splits, and its rooting on the edge with side `C` by
`rerootClusters`.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- Algorithm 1's tag of the node `U` of `H`: a speciation exactly when the species below its
children are pairwise disjoint. -/
def tagSpec (H : Finset (Finset L)) (α : L → X) (U : Finset L) : Bool :=
  decide (∀ A ∈ childClusters H U, ∀ B ∈ childClusters H U, A ≠ B → Disjoint (A.image α) (B.image α))

/-- What `TAG(u)` adds at the node `U` of `H`: `0` for a speciation; for a duplication, `1` if
`α(u_l) = α(u_r)`, `2` if one of `α(u_l)`, `α(u_r)` is `α(u)` and they differ, `3` otherwise. -/
def tagCost (H : Finset (Finset L)) (α : L → X) (U : Finset L) : ℕ :=
  if 2 ≤ #U then
    if tagSpec H α U then 0
    else if ∃ A ∈ childClusters H U, A.image α = U.image α then
      (if ∀ A ∈ childClusters H U, ∀ B ∈ childClusters H U, A.image α = B.image α then 1 else 2)
    else 3
  else 0

/-- `TAG(u)`: the score of the node `U`, computed recursively, `TAG(u_l) + TAG(u_r)` plus what `U`
adds. -/
def tagScore (H : Finset (Finset L)) (α : L → X) (U : Finset L) : ℕ :=
  if 2 ≤ #U then
    (∑ A ∈ (childClusters H U).attach, tagScore H α A.1) + tagCost H α U
  else 0
termination_by #U
decreasing_by exact card_lt_card (mem_filter.1 A.2).2.1

/-- `TAGANDROOT`: rooting the unrooted tree `T` (the sides of its splits) on the edge with side `C`
minimizes the score: `C` is a possible output of the loop of Algorithm 1, whatever the order of the
edges. -/
def IsTagAndRootOutput (T : Finset (Finset L)) (α : L → X) (C : Finset L) : Prop :=
  C ∈ T ∧ ∀ C' ∈ T, tagScore (rerootClusters T C) α univ ≤ tagScore (rerootClusters T C') α univ

/-- **`TAG` counts the events** (`alg1:score`). The score of the root is the sum, over the nodes, of
what each adds. -/
theorem tagScore_univ (H : Finset (Finset L)) (hH : IsBinaryHierarchy H) (α : L → X) :
    tagScore H α univ = ∑ U ∈ H, tagCost H α U := by
  sorry

/-- **The three scenarios** (`alg1:cost`). At a node with children `A`, `B`, what `TAG` adds is `0`
for a speciation, and for a duplication one duplication plus the losses: none when `α(A) = α(B)`, one
when one of `α(A)`, `α(B)` strictly contains the other, two otherwise. -/
theorem tagCost_eq {H : Finset (Finset L)} (hH : IsBinaryHierarchy H) (α : L → X) {U A B : Finset L}
    (hU : U ∈ H) (hA : A ∈ childClusters H U) (hB : B ∈ childClusters H U) (hAB : A ≠ B) :
    tagCost H α U =
      if Disjoint (A.image α) (B.image α) then 0
      else 1 + (if A.image α = B.image α then 0
        else if A.image α ⊂ B.image α ∨ B.image α ⊂ A.image α then 1 else 2) := by
  sorry

/-- **The tags of Algorithm 1** (`alg1:tags`). They satisfy Definition 1, and a node is tagged as a
duplication only when no tagging satisfying Definition 1 can tag it as a speciation. -/
theorem tagSpec_iff {H : Finset (Finset L)} (hH : IsBinaryHierarchy H) (α : L → X) {U A B : Finset L}
    (hU : U ∈ H) (hA : A ∈ childClusters H U) (hB : B ∈ childClusters H U) (hAB : A ≠ B) :
    tagSpec H α U = true ↔ Disjoint (A.image α) (B.image α) := by
  sorry

/-- **The running time of `TAG`** (`alg1:time:tag`, "quadratic time per rooting"). Charging each node the
sizes of the species sets that it compares, at most the number of genes below it, `TAG` costs at most
`m²` operations on a tree with `m` genes. -/
theorem tag_operations_le (H : Finset (Finset L)) (hH : IsBinaryHierarchy H) :
    ∑ U ∈ H.filter (fun U => 2 ≤ #U), #U ≤ Fintype.card L ^ 2 := by
  sorry

/-- **The running time of `TAGANDROOT`** (`alg1:time`, "cubic time to find an optimal rooting"). Over
the rootings on the `2m - 3` edges of a binary unrooted tree with `m ≥ 2` genes, at most `2m³`
operations. -/
theorem tagAndRoot_operations_le (T : Finset (Finset L)) (hT : IsBinaryTree T) :
    ∑ C ∈ T, ∑ U ∈ (rerootClusters T C).filter (fun U => 2 ≤ #U), #U ≤
      2 * Fintype.card L ^ 3 := by
  sorry

/-- **Rooting along speciations** (`claim1:duploss`, the supplement's sketch of Claim 1). Rerooting a
binary rooted tree on the branch above a cluster `C` when every node strictly above `C` is tagged as
a speciation by Algorithm 1 keeps the number of duplications and losses; so a rooting that minimizes
it still does after the move. -/
theorem tagScore_reroot {H : Finset (Finset L)} (hH : IsBinaryHierarchy H) (α : L → X)
    {C : Finset L} (hC : C ∈ H) (hCu : C ≠ univ)
    (hpath : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → tagSpec H α V = true) :
    tagScore (rerootClusters H C) α univ = tagScore H α univ := by
  sorry

end AstralPro
