module

public import AstralPro.Score.Defs

/-!
# Deciding the definitions on explicit gene trees

Mathlib decides `∀ a ∈ s, p a`, `s ⊆ t`, `s ⊂ t`, `s.Nonempty` and `Disjoint s t` on finite sets
through `Multiset.attach`, which the kernel reduces slowly. The scoped instances of
`AstralPro.FigDecide` decide them on the underlying lists.

The definitions on gene trees (`lca`, `childClusters`, the anchors and the anchor LCA, SQs, the sides
of the splits, the per-locus quartet score) carry the decision procedures of the instances in scope
where they are defined. They are restated here with the instances of `FigDecide`, as `fig_*`, with
the proof that the two agree. On a gene tree whose internal nodes are the unions of their left and
right children (`GeneTree.fig_Oriented`), the anchors of a quartet are read off these two children
(`GeneTree.fig_anchors_eq`). On an explicit tree, `decide +kernel` evaluates the restatements.
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

namespace FigDecide

variable {α : Type*}

/-- `∀ a ∈ s, p a`, decided on a list of the elements of `s`. -/
scoped instance (priority := high) fig_decForall {s : Finset α} {p : α → Prop} [DecidablePred p] :
    Decidable (∀ a ∈ s, p a) :=
  Multiset.decidableForallMultiset

/-- `∃ a ∈ s, p a`, decided on a list of the elements of `s`. -/
scoped instance (priority := high) fig_decExists {s : Finset α} {p : α → Prop} [DecidablePred p] :
    Decidable (∃ a ∈ s, p a) :=
  Multiset.decidableExistsMultiset

/-- `∀ a, p a` on a finite type, decided on a list of its elements. -/
scoped instance (priority := 5000) fig_decForallFintype [Fintype α] {p : α → Prop}
    [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a ∈ (univ : Finset α), p a) (by simp)

variable [DecidableEq α]

/-- `s ⊆ t`, decided on a list of the elements of `s`. -/
scoped instance (priority := high) fig_decSubset {s t : Finset α} : Decidable (s ⊆ t) :=
  decidable_of_iff (∀ a ∈ s, a ∈ t) Iff.rfl

/-- `s ⊂ t`, decided on lists of the elements of `s` and `t`. -/
scoped instance (priority := high) fig_decSSubset {s t : Finset α} : Decidable (s ⊂ t) :=
  decidable_of_iff (s ⊆ t ∧ ¬ t ⊆ s) Iff.rfl

/-- `s.Nonempty`, decided on a list of the elements of `s`. -/
scoped instance (priority := high) fig_decNonempty {s : Finset α} : Decidable s.Nonempty :=
  decidable_of_iff (∃ a ∈ s, True) (by simp [Finset.Nonempty])

/-- `Disjoint s t`, decided on a list of the elements of `s`. -/
scoped instance (priority := high) fig_decDisjoint {s t : Finset α} : Decidable (Disjoint s t) :=
  decidable_of_iff (∀ a ∈ s, a ∉ t) disjoint_left.symm

end FigDecide

open scoped FigDecide

section Hierarchy

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `lca`, with the instances of `FigDecide`. -/
def fig_lca (H : Finset (Finset α)) (T : Finset α) : Finset α :=
  (H.filter (T ⊆ ·)).inf id

theorem fig_lca_eq (H : Finset (Finset α)) (T : Finset α) : lca H T = fig_lca H T := by
  unfold lca fig_lca
  congr

/-- `childClusters`, with the instances of `FigDecide`. -/
def fig_childClusters (H : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

theorem fig_childClusters_eq (H : Finset (Finset α)) (A : Finset α) :
    childClusters H A = fig_childClusters H A := by
  unfold childClusters fig_childClusters
  congr

omit [DecidableEq α] in
/-- `IsHierarchy`, with a bounded quantifier over the leaves. -/
theorem fig_isHierarchy_iff (H : Finset (Finset α)) :
    IsHierarchy H ↔ univ ∈ H ∧ (∀ x ∈ (univ : Finset α), {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
      ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  simp [IsHierarchy]

end Hierarchy

variable {X : Type*} [DecidableEq X]

namespace GeneTree

variable (G : GeneTree X)

/-- The tree is a hierarchy, and each internal node `U` is the union of the clusters `G.left U` and
`G.right U = U \ G.left U`. -/
def fig_Oriented : Prop :=
  IsHierarchy G.clusters ∧
    ∀ U ∈ G.clusters, 2 ≤ #U → G.left U ∈ G.clusters ∧ G.right U ∈ G.clusters ∧ G.left U ⊆ U

/-- The anchors, read off the left and right children. -/
def fig_anchors (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  G.clusters.filter fun U =>
    2 ≤ #U ∧ (G.left U ∩ Q).Nonempty ∧ (G.right U ∩ Q).Nonempty ∧ ¬ Q ⊆ U

/-- The anchor LCA, from `fig_anchors`. -/
def fig_anchorLCA (Q : Finset (Fin G.m)) : Finset (Fin G.m) :=
  fig_lca G.clusters ((G.fig_anchors Q).sup id)

/-- `IsSQ`, with the triples of `Q` as a finite set. -/
def fig_IsSQ (Q : Finset (Fin G.m)) : Prop :=
  #Q = 4 ∧ #(G.species Q) = 4 ∧ ∀ T ∈ Q.powersetCard 3, G.spec (fig_lca G.clusters T) = true

instance (Q : Finset (Fin G.m)) : Decidable (G.fig_IsSQ Q) := by
  unfold fig_IsSQ; infer_instance

/-- The SQs, from `fig_IsSQ`. -/
def fig_sqs : Finset (Finset (Fin G.m)) :=
  (univ.powersetCard 4).filter G.fig_IsSQ

/-- `IsUnbalanced`, from `fig_anchors`. -/
def fig_IsUnbalanced (Q : Finset (Fin G.m)) : Prop :=
  ∃ u ∈ G.fig_anchors Q, ∃ v ∈ G.fig_anchors Q, u ⊂ v

instance (Q : Finset (Fin G.m)) : Decidable (G.fig_IsUnbalanced Q) := by
  unfold fig_IsUnbalanced; infer_instance

/-- `geneSides`, with the instances of `FigDecide`. -/
def fig_geneSides (Q : Finset (Fin G.m)) : Finset (Finset X) :=
  ((G.clusters.filter fun C => (C ∩ Q).Nonempty ∧ ¬ Q ⊆ C).image fun C => G.species (C ∩ Q)) ∪
    ((G.clusters.filter fun C => (C ∩ Q).Nonempty ∧ ¬ Q ⊆ C).image fun C => G.species (Q \ C))

variable {G}

omit [DecidableEq X] in
theorem fig_childClusters_eq_pair (h : G.fig_Oriented) {U : Finset (Fin G.m)} (hU : U ∈ G.clusters)
    (h2 : 2 ≤ #U) : childClusters G.clusters U = {G.left U, G.right U} := by
  obtain ⟨hl, hr, hsub⟩ := h.2 U hU h2
  exact h.1.childClusters_eq_pair hl hr disjoint_sdiff (union_sdiff_of_subset hsub)

omit [DecidableEq X] in
theorem fig_anchors_eq (h : G.fig_Oriented) (Q : Finset (Fin G.m)) :
    G.anchors Q = G.fig_anchors Q := by
  ext U
  rw [anchors, fig_anchors, mem_filter, mem_filter, IsAnchor]
  constructor
  · rintro ⟨hU, -, h2, hC, hQ⟩
    rw [fig_childClusters_eq_pair h hU h2] at hC
    exact ⟨hU, h2, hC _ (mem_insert_self _ _), hC _ (mem_insert_of_mem (mem_singleton_self _)), hQ⟩
  · rintro ⟨hU, h2, hl, hr, hQ⟩
    refine ⟨hU, hU, h2, ?_, hQ⟩
    rw [fig_childClusters_eq_pair h hU h2]
    intro C hC
    rcases mem_insert.1 hC with rfl | hC
    · exact hl
    · rw [mem_singleton.1 hC]
      exact hr

omit [DecidableEq X] in
theorem fig_anchorLCA_eq (h : G.fig_Oriented) (Q : Finset (Fin G.m)) :
    G.anchorLCA Q = G.fig_anchorLCA Q := by
  rw [anchorLCA, fig_anchorLCA, fig_anchors_eq h, fig_lca_eq]

omit [DecidableEq X] in
theorem fig_lcaOf_eq (G : GeneTree X) : G.lcaOf = fig_lca G.clusters :=
  funext (fig_lca_eq G.clusters)

theorem fig_isSQ_iff (Q : Finset (Fin G.m)) : G.IsSQ Q ↔ G.fig_IsSQ Q := by
  simp only [IsSQ, fig_IsSQ, mem_powersetCard, and_imp, fig_lca_eq]

theorem fig_sqs_eq : G.sqs = G.fig_sqs := by
  ext Q
  simp only [sqs, fig_sqs, mem_filter, fig_isSQ_iff]

omit [DecidableEq X] in
theorem fig_isUnbalanced_iff (h : G.fig_Oriented) (Q : Finset (Fin G.m)) :
    G.IsUnbalanced Q ↔ G.fig_IsUnbalanced Q := by
  simp only [IsUnbalanced, fig_IsUnbalanced, fig_anchors_eq h]

theorem fig_geneSides_eq (Q : Finset (Fin G.m)) : G.geneSides Q = G.fig_geneSides Q := by
  unfold geneSides fig_geneSides
  congr

/-- The conditions of Definition 1 on the tags, with the children given by `fig_Oriented`, make
`G` a tagged tree. -/
theorem fig_isTagged (h : G.fig_Oriented)
    (hspec : ∀ U ∈ G.clusters, 2 ≤ #U → G.spec U = true →
      Disjoint (G.species (G.left U)) (G.species (G.right U))) : G.IsTagged where
  binary := ⟨h.1, fun A hA h2 => ⟨G.left A, (h.2 A hA h2).1, G.right A, (h.2 A hA h2).2.1,
    disjoint_sdiff, union_sdiff_of_subset (h.2 A hA h2).2.2⟩⟩
  left_mem U hU h2 := by
    rw [fig_childClusters_eq_pair h hU h2]
    exact mem_insert_self _ _
  disjoint_of_spec := hspec

end GeneTree

section Score

variable [Fintype X]

/-- `speciesSides`, with the instances of `FigDecide`. -/
def fig_speciesSides (T : Finset (Finset X)) (s : Finset X) : Finset (Finset X) :=
  (T.filter fun A => (A ∩ s).Nonempty ∧ (s \ A).Nonempty).image (· ∩ s)

omit [Fintype X] in
theorem fig_speciesSides_eq (T : Finset (Finset X)) (s : Finset X) :
    speciesSides T s = fig_speciesSides T s := by
  unfold speciesSides fig_speciesSides
  congr

namespace GeneTree

variable (G : GeneTree X)

/-- `Matches`, from `fig_geneSides` and `fig_speciesSides`. -/
def fig_Matches (T : Finset (Finset X)) (Q : Finset (Fin G.m)) : Prop :=
  G.fig_geneSides Q = fig_speciesSides T (G.species Q)

instance (T : Finset (Finset X)) (Q : Finset (Fin G.m)) : Decidable (G.fig_Matches T Q) := by
  unfold fig_Matches; infer_instance

/-- The per-locus quartet score, from the restatements. -/
def fig_plScore (T : Finset (Finset X)) : ℕ :=
  #((G.fig_sqs.filter (G.fig_Matches T)).image fun Q => (G.species Q, G.fig_anchorLCA Q))

variable {G}

omit [Fintype X] in
theorem fig_matches_iff (T : Finset (Finset X)) (Q : Finset (Fin G.m)) :
    G.Matches T Q ↔ G.fig_Matches T Q := by
  rw [Matches, fig_Matches, fig_geneSides_eq, fig_speciesSides_eq]

omit [Fintype X] in
theorem fig_plScore_eq (h : G.fig_Oriented) (T : Finset (Finset X)) :
    G.plScore T = G.fig_plScore T := by
  unfold plScore fig_plScore
  rw [fig_sqs_eq]
  congr 1
  ext p
  simp only [mem_image, mem_filter, fig_matches_iff, fig_anchorLCA_eq h]

end GeneTree

end Score

end AstralPro
