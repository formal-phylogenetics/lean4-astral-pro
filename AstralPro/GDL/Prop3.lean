module

public import AstralPro.GDL.Model
public import AstralPro.Algorithm.TagAndRoot

/-!
# Proposition 3: under GDL, every SQ has the topology of the species tree

Zhang et al. 2020, "Statistical Consistency", Proposition 3, with its proof in the supplement: each
node of a correctly tagged gene tree generated under GDL corresponds to a node of the species tree,
where its speciation happened or below which its duplication happened (a reconciliation,
`GeneTree.IsReconciled`); the two children of a speciation go below different children of its node.
The observed gene trees of the model are reconciled with the species tree
(`GDLModel.observed_isReconciled`), so every SQ has the topology of the species tree
(`GDLModel.prop3`), and the species tree maximizes the per-locus score (`GDLModel.plScore_le`). The
Discussion's remark that Algorithm 1 may tag wrongly (`tagging_can_fail`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology
open AstralProChallenge (IsGDLSample)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A reconciliation `ρ` of the tagged gene tree `G` with the rooted species tree `σ` (its clusters):
each node of `G` goes to the node of `σ` at or above which its event happened. A gene goes to its
species, a node lies below the nodes of its ancestors, and the two children of a speciation go below
the two children of its node. -/
structure GeneTree.IsReconciled (G : GeneTree X) (σ : Finset (Finset X))
    (ρ : Finset (Fin G.m) → Finset X) : Prop where
  mem : ∀ U ∈ G.clusters, ρ U ∈ σ
  leaf : ∀ g, ρ {g} = {G.label g}
  mono : ∀ U ∈ G.clusters, ∀ V ∈ G.clusters, U ⊆ V → ρ U ⊆ ρ V
  spec : ∀ U ∈ G.internal, G.spec U = true → ∃ A₁ ∈ childClusters σ (ρ U),
    ∃ A₂ ∈ childClusters σ (ρ U), A₁ ≠ A₂ ∧ ρ (G.left U) ⊆ A₁ ∧ ρ (G.right U) ⊆ A₂

/-- **Proposition 3, from a reconciliation** (`prop3:reconciled`). Every SQ of a tagged gene tree reconciled with
the rooted species tree `σ` has the topology of `σ`. -/
theorem prop3_of_isReconciled {G : GeneTree X} (hG : G.IsTagged) {σ : Finset (Finset X)}
    (hσ : IsHierarchy σ) {ρ : Finset (Fin G.m) → Finset X} (hρ : G.IsReconciled σ ρ)
    {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) : G.Matches (unroot σ) Q := by
  sorry

namespace GDLModel

variable (M : GDLModel X)

/-- **The support of the model** (`prop3:support`). The observed gene tree of a history of positive
probability is a tagged tree, correctly rooted and tagged, reconciled with the species tree. -/
theorem observed_isReconciled {h : History} (hh : M.law h ≠ 0) (hs : M.Survives h) :
    (M.obs h).IsTagged ∧ ∃ ρ, (M.obs h).IsReconciled M.σ.clusters ρ := by
  sorry
/-- **Proposition 3** (`prop3`). Under the GDL model, every SQ of every correctly tagged and rooted
gene tree has the topology of the species tree. -/
theorem prop3 {h : History} (hh : M.condLaw h ≠ 0) :
    (M.obs h).IsTagged ∧
      ∀ Q ∈ (M.obs h).sqs, (M.obs h).Matches (unroot M.σ.clusters) Q := by
  sorry
/-- **The species tree maximizes the per-locus score** (`sc:max`). On every observed gene tree, the
unrooted species tree scores at least as much as every tree. -/
theorem plScore_le {h : History} (hh : M.condLaw h ≠ 0) (T : Finset (Finset X)) :
    (M.obs h).plScore T ≤ (M.obs h).plScore (unroot M.σ.clusters) := by
  sorry

end GDLModel

/-- **Tagging can fail** (`disc:tags`, Discussion: "The algorithm we use is not guaranteed to find the
correct tags or the root under complex scenarios involving gene duplication and subsequent losses").
A gene family of positive probability whose correct tag at a node differs from the tag that
Algorithm 1 gives it. -/
theorem tagging_can_fail :
    ∃ (M : GDLModel (Fin 2)) (h : History), M.condLaw h ≠ 0 ∧
      ∃ U ∈ (M.obs h).internal,
        (M.obs h).spec U ≠ tagSpec (M.obs h).clusters (M.obs h).label U := by
  sorry

end AstralPro
