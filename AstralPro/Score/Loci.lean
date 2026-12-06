module

public import AstralPro.Score.Quartets

/-!
# Proposition 2: loci

Zhang et al. 2020, "Notations and Definitions" and Proposition 2. Each duplication creates a new
genomic locus, and each locus but the original one has a parent locus, in which the duplication
happened. Each node of a gene tree, an ancestral or present-day gene, belongs to a locus: the
children of a speciation node stay in the locus of their parent, and at a duplication node one
child stays in the locus of its parent while the other is in a new locus, whose parent is the
locus of the duplication (`IsLocusHistory`). Proposition 2: the genes of an SQ below its anchor LCA
`w` all trace back, at the time of the speciation `w`, to the locus of `w`.
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

/-- The loci `locus U` of the nodes `U` of the tagged tree `G`, with the parent of each locus
(`none` for the original locus), as the tags of `G` say: the children of a speciation node are in
its locus, and of the two children of a duplication node one is in its locus and the other in a
locus whose parent is its locus. -/
structure IsLocusHistory (G : GeneTree X) {Λ : Type*} (locus : Finset (Fin G.m) → Λ)
    (parent : Λ → Option Λ) : Prop where
  spec_child : ∀ U ∈ G.internal, G.spec U = true → ∀ C ∈ childClusters G.clusters U,
    locus C = locus U
  dup_child : ∀ U ∈ G.internal, G.spec U = false → ∃ C ∈ childClusters G.clusters U,
    ∃ C' ∈ childClusters G.clusters U, C ≠ C' ∧ locus C = locus U ∧ parent (locus C') = some (locus U)

/-- The locus `ℓ` is an ancestor of the locus `ℓ'`, or `ℓ' = ℓ`: following parents from `ℓ'` leads
to `ℓ`. -/
def LocusAncestor {Λ : Type*} (parent : Λ → Option Λ) (ℓ ℓ' : Λ) : Prop :=
  Relation.ReflTransGen (fun a b => parent b = some a) ℓ ℓ'

omit [Fintype X] in
/-- The loci of the nodes below a node `W` of a tagged tree descend from the locus of `W`. By
induction down from `W`: a child of a speciation node is in the locus of its parent, and a child of
a duplication node is in the locus of its parent or in a new locus whose parent is that locus. -/
theorem quartets_locusAncestor {G : GeneTree X} (hG : G.IsTagged) {Λ : Type*}
    {locus : Finset (Fin G.m) → Λ} {parent : Λ → Option Λ} (hL : G.IsLocusHistory locus parent)
    {W V : Finset (Fin G.m)} (hW : W ∈ G.clusters) (hV : V ∈ G.clusters) (hVW : V ⊆ W) :
    LocusAncestor parent (locus W) (locus V) := by
  have hH := hG.binary.1
  suffices ∀ n, ∀ V ∈ G.clusters, V ⊆ W → #W - #V = n →
      LocusAncestor parent (locus W) (locus V) from this _ V hV hVW rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hV hVW hn
    rcases hVW.eq_or_ssubset with rfl | hVW'
    · exact Relation.ReflTransGen.refl
    · -- the parent `P` of `V` is below `W`, so its locus descends from that of `W`
      have hVu : V ≠ univ := fun e => not_subset_of_ssubset hVW' (by rw [e]; exact subset_univ W)
      have hP := hH.parentCluster_mem hV hVu
      have hVP := hH.ssubset_parentCluster hV hVu
      have hPW : parentCluster G.clusters V ⊆ W := parentCluster_subset hW hVW'
      have hch := hH.mem_childClusters_parentCluster hV hVu
      generalize parentCluster G.clusters V = P at hP hVP hPW hch
      have ihP := ih (#W - #P) (by have := card_lt_card hVP; have := card_le_card hPW; omega)
        P hP hPW rfl
      have hPint : P ∈ G.internal := mem_filter.2 ⟨hP, quartets_two_le_card hG hch⟩
      cases hs : G.spec P
      · -- a duplication: `V` stays in the locus of `P`, or is in a new locus whose parent is the
        -- locus of `P`
        obtain ⟨C, hC, C', hC', hCC', hl, hp⟩ := hL.dup_child P hPint hs
        rw [quartets_childClusters_eq_pair hG hP hC hC' hCC', mem_insert, mem_singleton] at hch
        rcases hch with rfl | rfl
        · rw [hl]
          exact ihP
        · exact ihP.tail hp
      · -- a speciation: `V` stays in the locus of `P`
        rw [hL.spec_child P hPint hs V hch]
        exact ihP

set_option linter.unusedSectionVars false in
/-- **Proposition 2** (`prop2`). In a correctly rooted and tagged tree, with the loci of its nodes,
the genes of an SQ `Q` below its anchor LCA `w` (three of them when `Q ◁ G`, four when `Q ⊥ G`) are
all in loci that descend from the locus of `w`: at the time of the speciation `w`, they share the
ancestral locus of `w`. This holds for every SQ of an equivalence class, since they share `w`. -/
theorem prop2 {G : GeneTree X} (hG : G.IsTagged) {Λ : Type*} {locus : Finset (Fin G.m) → Λ}
    {parent : Λ → Option Λ} (hL : G.IsLocusHistory locus parent) {Q : Finset (Fin G.m)}
    (hQ : G.IsSQ Q) :
    #(Q.filter (· ∈ G.anchorLCA Q)) = (if G.IsUnbalanced Q then 3 else 4) ∧
      ∀ x ∈ Q, x ∈ G.anchorLCA Q → LocusAncestor parent (locus (G.anchorLCA Q)) (locus {x}) := by
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG hQ.1
  have hW₁W := (mem_childClusters.1 hW₁).2.1.subset
  have hW₂W := (mem_childClusters.1 hW₂).2.1.subset
  have hdisj := hG.binary.1.disjoint_of_mem_childClusters hW₁ hW₂ hne
  have hac : a ≠ c := fun e => disjoint_left.1 hdisj ha (e ▸ hc)
  have hbc : b ≠ c := fun e => disjoint_left.1 hdisj hb (e ▸ hc)
  -- the anchor LCA `w` is `W`
  have hw : G.anchorLCA {a, b, c, d} = W := by
    rcases hd with hd | ⟨hcd, hd⟩
    · exact (quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd).2.2.2.2.2.2
    · exact (quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd).2.2.2.2.2.2.2.2
  rw [hw]
  refine ⟨?_, fun x _ hx =>
    quartets_locusAncestor hG hL hW (hG.binary.1.2.1 x) (singleton_subset_iff.2 hx)⟩
  rcases hd with hd | ⟨hcd, hd⟩
  · -- `(((a, b), c), d)`: the genes below `w` are `a, b, c`
    rw [ite_eq_left (quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd).2.2.2.2.2.1]
    have : ({a, b, c, d} : Finset (Fin G.m)).filter (· ∈ W) = {a, b, c} := by
      simp [filter_insert, filter_singleton, hW₁W ha, hW₁W hb, hW₂W hc, hd]
    rw [this, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  · -- `((a, b), (c, d))`: the four genes are below `w`
    rw [ite_eq_right (quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd).2.2.2.2.2.2.2.1]
    have : ({a, b, c, d} : Finset (Fin G.m)).filter (· ∈ W) = {a, b, c, d} := by
      simp [filter_insert, filter_singleton, hW₁W ha, hW₁W hb, hW₂W hc, hW₂W hd]
    rw [this, hQ.1]

end GeneTree

end AstralPro
