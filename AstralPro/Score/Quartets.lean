module

public import AstralPro.Score.Defs

/-!
# Anchors, topologies, speciation-driven quartets, and Proposition 1

Zhang et al. 2020, Materials and Methods: a quartet of a binary rooted tree has exactly two anchors
(`card_anchors`) and one of two rooted topologies (`topologies`); Definition 2's second form of
the SQs (`isSQ_iff`); Proposition 1, equivalent SQs have isomorphic species trees (`prop1`); and
Lemma 1, mapping from left is a property of the equivalence class (`lemma1`).

The proofs rest on the shape of a quartet (`quartets_exists_config`): two of its genes below one
child of a node `W`, a third below the other child, and the fourth outside `W` or below that other
child; and on the anchors, the tree `G|Q` and the anchor LCA of each of these two topologies
(`quartets_unbalanced`, `quartets_balanced`).
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

variable {G : GeneTree X}

/-- `G|Q`: the rooted tree that `G` induces on the genes `Q`, by its clusters. -/
def restrict (G : GeneTree X) (Q : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  (G.clusters.filter fun C => (C ∩ Q).Nonempty).image (· ∩ Q)

/-! ### The children of the nodes of a tagged tree -/

omit [Fintype X] in
/-- A cluster with a child has at least two genes. -/
theorem quartets_two_le_card (hG : G.IsTagged) {U C : Finset (Fin G.m)}
    (hC : C ∈ childClusters G.clusters U) : 2 ≤ #U := by
  obtain ⟨hCH, hCU, -⟩ := mem_childClusters.1 hC
  have h₁ := card_lt_card hCU
  have h₂ := card_pos.2 (hG.binary.1.2.2.1 C hCH)
  omega

omit [Fintype X] in
/-- The children of a node `U` of a tagged tree with a child `C` are `C` and one other child. -/
theorem quartets_childClusters_eq (hG : G.IsTagged) {U C : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (hC : C ∈ childClusters G.clusters U) :
    ∃ C', C' ≠ C ∧ childClusters G.clusters U = {C, C'} := by
  have h2 := (isBinaryHierarchy_iff_card_childClusters.1 hG.binary).2 U hU
    (quartets_two_le_card hG hC)
  obtain ⟨x, y, hxy, hch⟩ := card_eq_two.1 h2
  rw [hch] at hC ⊢
  rcases mem_insert.1 hC with rfl | h
  · exact ⟨y, hxy.symm, rfl⟩
  · rw [mem_singleton] at h
    subst h
    exact ⟨x, hxy, pair_comm _ _⟩

omit [Fintype X] in
/-- The children of a node `U` of a tagged tree with two different children `C₁`, `C₂` are `C₁`
and `C₂`. -/
theorem quartets_childClusters_eq_pair (hG : G.IsTagged) {U C₁ C₂ : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h₁ : C₁ ∈ childClusters G.clusters U)
    (h₂ : C₂ ∈ childClusters G.clusters U) (hne : C₁ ≠ C₂) :
    childClusters G.clusters U = {C₁, C₂} := by
  obtain ⟨C', -, hch⟩ := quartets_childClusters_eq hG hU h₁
  rw [hch] at h₂ ⊢
  rcases mem_insert.1 h₂ with h | h
  · exact absurd h.symm hne
  · rw [mem_singleton.1 h]

omit [Fintype X] in
/-- Each gene below a node with two different children `C₁`, `C₂` is below one of them. -/
theorem quartets_mem_or_mem (hG : G.IsTagged) {U C₁ C₂ : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h₁ : C₁ ∈ childClusters G.clusters U)
    (h₂ : C₂ ∈ childClusters G.clusters U) (hne : C₁ ≠ C₂) {x : Fin G.m} (hx : x ∈ U) :
    x ∈ C₁ ∨ x ∈ C₂ := by
  obtain ⟨D, hD, hxD⟩ := hG.binary.1.exists_mem_childClusters (quartets_two_le_card hG h₁) hx
  rw [quartets_childClusters_eq_pair hG hU h₁ h₂ hne, mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl
  exacts [Or.inl hxD, Or.inr hxD]

omit [Fintype X] in
/-- A cluster strictly below a node with two different children `C₁`, `C₂` is below one of them. -/
theorem quartets_subset_or_subset (hG : G.IsTagged) {U C₁ C₂ : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h₁ : C₁ ∈ childClusters G.clusters U)
    (h₂ : C₂ ∈ childClusters G.clusters U) (hne : C₁ ≠ C₂) {V : Finset (Fin G.m)}
    (hV : V ∈ G.clusters) (hVU : V ⊂ U) : V ⊆ C₁ ∨ V ⊆ C₂ := by
  obtain ⟨D, hD, hVD⟩ := hG.binary.1.exists_mem_childClusters_superset hV hVU
  rw [quartets_childClusters_eq_pair hG hU h₁ h₂ hne, mem_insert, mem_singleton] at hD
  rcases hD with rfl | rfl
  exacts [Or.inl hVD, Or.inr hVD]

omit [Fintype X] in
/-- At a node `U` of a tagged tree with children `C₁ ≠ C₂`, if the left child is `C₁` then the
right child is `C₂`. -/
theorem quartets_right_eq (hG : G.IsTagged) {U C₁ C₂ : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h₁ : C₁ ∈ childClusters G.clusters U)
    (h₂ : C₂ ∈ childClusters G.clusters U) (hne : C₁ ≠ C₂) (hl : G.left U = C₁) :
    G.right U = C₂ := by
  ext x
  simp only [GeneTree.right, mem_sdiff, hl]
  constructor
  · rintro ⟨hxU, hx₁⟩
    exact (quartets_mem_or_mem hG hU h₁ h₂ hne hxU).resolve_left hx₁
  · intro hx₂
    exact ⟨(mem_childClusters.1 h₂).2.1.subset hx₂,
      disjoint_right.1 (hG.binary.1.disjoint_of_mem_childClusters h₁ h₂ hne) hx₂⟩

omit [Fintype X] in
/-- **Definition 1, at the children of a speciation.** The species below the two children of a
node tagged as a speciation are disjoint. -/
theorem quartets_disjoint_species (hG : G.IsTagged) {U C₁ C₂ : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (hs : G.spec U = true) (h₁ : C₁ ∈ childClusters G.clusters U)
    (h₂ : C₂ ∈ childClusters G.clusters U) (hne : C₁ ≠ C₂) :
    Disjoint (G.species C₁) (G.species C₂) := by
  have hU2 := quartets_two_le_card hG h₁
  have hdis := hG.disjoint_of_spec U hU hU2 hs
  have hl := hG.left_mem U hU hU2
  rw [quartets_childClusters_eq_pair hG hU h₁ h₂ hne, mem_insert, mem_singleton] at hl
  rcases hl with hl | hl
  · rwa [quartets_right_eq hG hU h₁ h₂ hne hl, hl] at hdis
  · rw [quartets_right_eq hG hU h₂ h₁ hne.symm hl, hl] at hdis
    exact hdis.symm

omit [Fintype X] in
/-- Below a speciation node `U` with children `C₁ ≠ C₂`, a gene `x` of `U` in the species of a
gene `y` of `C₁` is below `C₁`. -/
theorem quartets_mem_of_label_eq (hG : G.IsTagged) {U C₁ C₂ : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (hs : G.spec U = true) (h₁ : C₁ ∈ childClusters G.clusters U)
    (h₂ : C₂ ∈ childClusters G.clusters U) (hne : C₁ ≠ C₂) {x y : Fin G.m} (hx : x ∈ U)
    (hy : y ∈ C₁) (hxy : G.label x = G.label y) : x ∈ C₁ := by
  refine (quartets_mem_or_mem hG hU h₁ h₂ hne hx).resolve_right fun hx₂ => ?_
  have hy₂ : G.label y ∈ G.species C₂ := by
    rw [← hxy]
    exact mem_image_of_mem _ hx₂
  exact disjoint_left.1 (quartets_disjoint_species hG hU hs h₁ h₂ hne) (mem_image_of_mem _ hy) hy₂

/-! ### Anchors -/

omit [Fintype X] in
/-- The children of the least common ancestor of a nonempty set `T` of genes all meet `T`. -/
theorem quartets_inter_nonempty_of_mem_childClusters_lca (hG : G.IsTagged)
    {T C : Finset (Fin G.m)} (hT : T.Nonempty)
    (hC : C ∈ childClusters G.clusters (G.lcaOf T)) : (C ∩ T).Nonempty := by
  have hL := hG.binary.1.lca_mem hT
  obtain ⟨C', hC'C, hch⟩ := quartets_childClusters_eq hG hL hC
  have hC' : C' ∈ childClusters G.clusters (G.lcaOf T) := by rw [hch]; simp
  by_contra hCT
  have hTC' : T ⊆ C' := fun t ht =>
    (quartets_mem_or_mem hG hL hC hC' hC'C.symm (subset_lca _ _ ht)).resolve_left
      fun htC => hCT ⟨t, mem_inter.2 ⟨htC, ht⟩⟩
  obtain ⟨hC'H, hC'L, -⟩ := mem_childClusters.1 hC'
  exact not_subset_of_ssubset hC'L (lca_subset hC'H hTC')

omit [Fintype X] in
/-- The least common ancestor of at least two genes `T` of `Q` is an anchor of `Q` when it does
not hold all of `Q`. -/
theorem quartets_isAnchor_lca (hG : G.IsTagged) {Q T : Finset (Fin G.m)} (hTQ : T ⊆ Q)
    (hT : 2 ≤ #T) (hQ : ¬ Q ⊆ G.lcaOf T) : G.IsAnchor Q (G.lcaOf T) := by
  have hTne : T.Nonempty := card_pos.1 (by omega)
  refine ⟨hG.binary.1.lca_mem hTne, hT.trans (card_le_card (subset_lca _ _)), fun C hC => ?_, hQ⟩
  obtain ⟨x, hx⟩ := quartets_inter_nonempty_of_mem_childClusters_lca hG hTne hC
  exact ⟨x, mem_inter.2 ⟨(mem_inter.1 hx).1, hTQ (mem_inter.1 hx).2⟩⟩

omit [Fintype X] in
/-- An anchor `U` of `Q` is the least common ancestor of the genes of `Q` below it. -/
theorem quartets_lca_inter_eq_of_isAnchor (hG : G.IsTagged) {Q U : Finset (Fin G.m)}
    (hU : G.IsAnchor Q U) : G.lcaOf (U ∩ Q) = U := by
  obtain ⟨hUH, hU2, hch, -⟩ := hU
  have hH := hG.binary.1
  obtain ⟨x, hx⟩ : U.Nonempty := card_pos.1 (by omega)
  obtain ⟨C, hC, -⟩ := hH.exists_mem_childClusters hU2 hx
  obtain ⟨y, hy⟩ := hch C hC
  have hne : (U ∩ Q).Nonempty :=
    ⟨y, mem_inter.2 ⟨(mem_childClusters.1 hC).2.1.subset (mem_inter.1 hy).1, (mem_inter.1 hy).2⟩⟩
  have hLU : G.lcaOf (U ∩ Q) ⊆ U := lca_subset hUH inter_subset_left
  by_contra hLne
  obtain ⟨D, hD, hLD⟩ :=
    hH.exists_mem_childClusters_superset (hH.lca_mem hne) (ssubset_of_subset_of_ne hLU hLne)
  obtain ⟨D', hD'D, hch'⟩ := quartets_childClusters_eq hG hUH hD
  have hD' : D' ∈ childClusters G.clusters U := by rw [hch']; simp
  obtain ⟨z, hz⟩ := hch D' hD'
  have hzD' := (mem_inter.1 hz).1
  have hzD : z ∈ D := hLD (subset_lca _ _
    (mem_inter.2 ⟨(mem_childClusters.1 hD').2.1.subset hzD', (mem_inter.1 hz).2⟩))
  exact disjoint_left.1 (hH.disjoint_of_mem_childClusters hD hD' hD'D.symm) hzD hzD'

omit [Fintype X] in
/-- An anchor of `Q` holds at least two genes of `Q`, one below each child. -/
theorem quartets_one_lt_card_inter_of_isAnchor (hG : G.IsTagged) {Q U : Finset (Fin G.m)}
    (hU : G.IsAnchor Q U) : 1 < #(U ∩ Q) := by
  obtain ⟨hUH, hU2, hch, -⟩ := hU
  obtain ⟨x, hx⟩ : U.Nonempty := card_pos.1 (by omega)
  obtain ⟨C, hC, -⟩ := hG.binary.1.exists_mem_childClusters hU2 hx
  obtain ⟨C', hC'C, hch'⟩ := quartets_childClusters_eq hG hUH hC
  have hC' : C' ∈ childClusters G.clusters U := by rw [hch']; simp
  obtain ⟨y, hy⟩ := hch C hC
  obtain ⟨z, hz⟩ := hch C' hC'
  rw [mem_inter] at hy hz
  refine one_lt_card.2 ⟨y, mem_inter.2 ⟨(mem_childClusters.1 hC).2.1.subset hy.1, hy.2⟩, z,
    mem_inter.2 ⟨(mem_childClusters.1 hC').2.1.subset hz.1, hz.2⟩, ?_⟩
  rintro rfl
  exact disjoint_left.1 (hG.binary.1.disjoint_of_mem_childClusters hC hC' hC'C.symm) hy.1 hz.1

omit [Fintype X] [DecidableEq X] in
/-- The clusters of `G|Q` are the nonempty traces on `Q` of the clusters of `G`. -/
theorem quartets_mem_restrict {Q T : Finset (Fin G.m)} :
    T ∈ G.restrict Q ↔ ∃ C ∈ G.clusters, (C ∩ Q).Nonempty ∧ C ∩ Q = T := by
  simp only [GeneTree.restrict, mem_image, mem_filter, and_assoc]

omit [Fintype X] in
/-- The anchors of `Q` are the least common ancestors of the clusters of `G|Q` with at least two
genes, other than `Q`. -/
theorem quartets_mem_anchors_iff (hG : G.IsTagged) {Q U : Finset (Fin G.m)} :
    U ∈ G.anchors Q ↔ ∃ T ∈ G.restrict Q, 2 ≤ #T ∧ T ≠ Q ∧ G.lcaOf T = U := by
  constructor
  · intro hU
    have hA : G.IsAnchor Q U := (mem_filter.1 hU).2
    have h1 := quartets_one_lt_card_inter_of_isAnchor hG hA
    refine ⟨U ∩ Q, quartets_mem_restrict.2 ⟨U, hA.1, card_pos.1 (by omega), rfl⟩, h1,
      fun h => hA.2.2.2 ?_, quartets_lca_inter_eq_of_isAnchor hG hA⟩
    rw [← h]
    exact inter_subset_left
  · rintro ⟨T, hT, hT2, hTQ, rfl⟩
    obtain ⟨C, hC, -, rfl⟩ := quartets_mem_restrict.1 hT
    have hA := quartets_isAnchor_lca hG inter_subset_right hT2 fun hQ =>
      hTQ (inter_eq_right.2 (hQ.trans (lca_subset hC inter_subset_left)))
    exact mem_filter.2 ⟨hA.1, hA⟩

omit [Fintype X] [DecidableEq X] in
/-- The trace of `C` on four genes, by the genes that `C` holds. -/
theorem quartets_inter_four {α : Type*} [DecidableEq α] (C : Finset α) (a b c d : α) :
    C ∩ {a, b, c, d} = ({a, b, c, d} : Finset α).filter (· ∈ C) := by
  rw [filter_mem_eq_inter, inter_comm]

/-! ### The two topologies -/

omit [Fintype X] in
/-- **The unbalanced topology `(((a, b), c), d)`.** Let `a ≠ b` be below one child `W₁` of `W`,
`c` below the other child `W₂`, and `d` outside `W`. Then `W` is the least common ancestor of
`a, b, c`; `lca{a, b}` is below `W₁` and holds `a, b` and no other gene of `{a, b, c, d}`; the
tree `G|{a, b, c, d}` is `(((a, b), c), d)`; the anchors of `{a, b, c, d}` are `lca{a, b}` and `W`,
the first inside the second; and `W` is its anchor LCA. -/
theorem quartets_unbalanced (hG : G.IsTagged) {W W₁ W₂ : Finset (Fin G.m)} {a b c d : Fin G.m}
    (hW : W ∈ G.clusters) (hW₁ : W₁ ∈ childClusters G.clusters W)
    (hW₂ : W₂ ∈ childClusters G.clusters W) (hne : W₁ ≠ W₂) (hab : a ≠ b) (ha : a ∈ W₁)
    (hb : b ∈ W₁) (hc : c ∈ W₂) (hd : d ∉ W) :
    G.lcaOf {a, b, c} = W ∧ G.lcaOf {a, b} ⊆ W₁ ∧ G.lcaOf {a, b} ∩ {a, b, c, d} = {a, b} ∧
      G.restrict {a, b, c, d} = {{a, b, c, d}, {a, b, c}, {a, b}, {a}, {b}, {c}, {d}} ∧
      G.anchors {a, b, c, d} = {G.lcaOf {a, b}, W} ∧ G.IsUnbalanced {a, b, c, d} ∧
      G.anchorLCA {a, b, c, d} = W := by
  have hH := hG.binary.1
  obtain ⟨hW₁H, hW₁W, -⟩ := mem_childClusters.1 hW₁
  obtain ⟨hW₂H, hW₂W, -⟩ := mem_childClusters.1 hW₂
  have hdisj := hH.disjoint_of_mem_childClusters hW₁ hW₂ hne
  have haW₂ : a ∉ W₂ := disjoint_left.1 hdisj ha
  have hbW₂ : b ∉ W₂ := disjoint_left.1 hdisj hb
  have hcW₁ : c ∉ W₁ := disjoint_right.1 hdisj hc
  have hdW₁ : d ∉ W₁ := fun h => hd (hW₁W.subset h)
  have hdW₂ : d ∉ W₂ := fun h => hd (hW₂W.subset h)
  have haW := hW₁W.subset ha
  have hbW := hW₁W.subset hb
  have hcW := hW₂W.subset hc
  have hac : a ≠ c := fun h => hcW₁ (h ▸ ha)
  have hbc : b ≠ c := fun h => hcW₁ (h ▸ hb)
  have hcd : c ≠ d := fun h => hd (h ▸ hcW)
  have hlca3 : G.lcaOf {a, b, c} = W := by
    refine (hH.lca_eq_iff (insert_nonempty _ _)).2 ⟨hW, ?_, fun D hD hsub => ?_⟩
    · simp [insert_subset_iff, haW, hbW, hcW]
    · rw [← hH.lca_pair_eq_of_mem_childClusters hW hW₁ hW₂ hne ha hc]
      exact lca_subset hD ((by simp [insert_subset_iff] : ({a, c} : Finset (Fin G.m)) ⊆
        {a, b, c}).trans hsub)
  have hP : G.lcaOf {a, b} ⊆ W₁ := lca_subset hW₁H (by simp [insert_subset_iff, ha, hb])
  have hPH : G.lcaOf {a, b} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
  have haP : a ∈ G.lcaOf {a, b} := subset_lca _ _ (by simp)
  have hbP : b ∈ G.lcaOf {a, b} := subset_lca _ _ (by simp)
  have hcP : c ∉ G.lcaOf {a, b} := fun h => hcW₁ (hP h)
  have hdP : d ∉ G.lcaOf {a, b} := fun h => hdW₁ (hP h)
  have hPQ : G.lcaOf {a, b} ∩ {a, b, c, d} = {a, b} := by
    rw [quartets_inter_four]
    simp [filter_insert, filter_singleton, haP, hbP, hcP, hdP]
  have hWQ : W ∩ {a, b, c, d} = {a, b, c} := by
    rw [quartets_inter_four]
    simp [filter_insert, filter_singleton, haW, hbW, hcW, hd]
  have hres : G.restrict {a, b, c, d} = {{a, b, c, d}, {a, b, c}, {a, b}, {a}, {b}, {c}, {d}} := by
    ext T
    rw [quartets_mem_restrict]
    constructor
    · rintro ⟨C, hC, hCne, rfl⟩
      rw [quartets_inter_four] at hCne ⊢
      by_cases hWC : W ⊆ C
      · have haC := hWC haW
        have hbC := hWC hbW
        have hcC := hWC hcW
        by_cases hdC : d ∈ C <;> simp [filter_insert, filter_singleton, haC, hbC, hcC, hdC]
      · rcases hH.2.2.2 C hC W hW with hCW | hWC' | hCW
        · rcases quartets_subset_or_subset hG hW hW₁ hW₂ hne hC
            (ssubset_of_subset_not_subset hCW hWC) with h | h
          · have hcC : c ∉ C := fun x => hcW₁ (h x)
            have hdC : d ∉ C := fun x => hdW₁ (h x)
            by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;>
              simp [filter_insert, filter_singleton, haC, hbC, hcC, hdC] at hCne ⊢
          · have haC : a ∉ C := fun x => haW₂ (h x)
            have hbC : b ∉ C := fun x => hbW₂ (h x)
            have hdC : d ∉ C := fun x => hdW₂ (h x)
            by_cases hcC : c ∈ C <;>
              simp [filter_insert, filter_singleton, haC, hbC, hcC, hdC] at hCne ⊢
        · exact absurd hWC' hWC
        · have haC : a ∉ C := fun x => disjoint_left.1 hCW x haW
          have hbC : b ∉ C := fun x => disjoint_left.1 hCW x hbW
          have hcC : c ∉ C := fun x => disjoint_left.1 hCW x hcW
          by_cases hdC : d ∈ C <;>
            simp [filter_insert, filter_singleton, haC, hbC, hcC, hdC] at hCne ⊢
    · intro hT
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨univ, hH.1, by simp, univ_inter _⟩
      · exact ⟨W, hW, ⟨a, mem_inter.2 ⟨haW, by simp⟩⟩, hWQ⟩
      · exact ⟨G.lcaOf {a, b}, hPH, ⟨a, mem_inter.2 ⟨haP, by simp⟩⟩, hPQ⟩
      all_goals exact ⟨_, hH.2.1 _, by simp, singleton_inter_of_mem (by simp)⟩
  have hanch : G.anchors {a, b, c, d} = {G.lcaOf {a, b}, W} := by
    ext U
    rw [quartets_mem_anchors_iff hG, hres]
    constructor
    · rintro ⟨T, hT, hT2, hTQ, rfl⟩
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hTQ
      · simp [hlca3]
      · simp
      all_goals simp at hT2
    · intro hU
      simp only [mem_insert, mem_singleton] at hU
      rcases hU with rfl | rfl
      · refine ⟨{a, b}, by simp, by rw [card_pair hab], fun h => ?_, rfl⟩
        have : c ∈ ({a, b} : Finset (Fin G.m)) := by rw [h]; simp
        simp [hac.symm, hbc.symm] at this
      · refine ⟨{a, b, c}, by simp,
          by have := card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩; omega, fun h => ?_, hlca3⟩
        have : d ∈ ({a, b, c} : Finset (Fin G.m)) := by rw [h]; simp
        exact hd (hlca3 ▸ subset_lca _ _ this)
  refine ⟨hlca3, hP, hPQ, hres, hanch, ⟨G.lcaOf {a, b}, by simp [hanch], W, by simp [hanch],
    hP.trans_ssubset hW₁W⟩, ?_⟩
  rw [anchorLCA, hanch, sup_insert, sup_singleton, id, id,
    union_eq_right.2 (hP.trans hW₁W.subset), lca_of_mem hW]

omit [Fintype X] in
/-- **The balanced topology `((a, b), (c, d))`.** Let `a ≠ b` be below one child `W₁` of `W` and
`c ≠ d` below the other child `W₂`. Then `W` is the least common ancestor of `a, b, c`;
`lca{a, b}` is below `W₁` and `lca{c, d}` below `W₂`, and each holds no other gene of
`{a, b, c, d}`; the tree `G|{a, b, c, d}` is `((a, b), (c, d))`; the anchors of `{a, b, c, d}` are
`lca{a, b}` and `lca{c, d}`, neither inside the other; and `W` is its anchor LCA. -/
theorem quartets_balanced (hG : G.IsTagged) {W W₁ W₂ : Finset (Fin G.m)} {a b c d : Fin G.m}
    (hW : W ∈ G.clusters) (hW₁ : W₁ ∈ childClusters G.clusters W)
    (hW₂ : W₂ ∈ childClusters G.clusters W) (hne : W₁ ≠ W₂) (hab : a ≠ b) (ha : a ∈ W₁)
    (hb : b ∈ W₁) (hcd : c ≠ d) (hc : c ∈ W₂) (hd : d ∈ W₂) :
    G.lcaOf {a, b, c} = W ∧ G.lcaOf {a, b} ⊆ W₁ ∧ G.lcaOf {c, d} ⊆ W₂ ∧
      G.lcaOf {a, b} ∩ {a, b, c, d} = {a, b} ∧ G.lcaOf {c, d} ∩ {a, b, c, d} = {c, d} ∧
      G.restrict {a, b, c, d} = {{a, b, c, d}, {a, b}, {c, d}, {a}, {b}, {c}, {d}} ∧
      G.anchors {a, b, c, d} = {G.lcaOf {a, b}, G.lcaOf {c, d}} ∧
      ¬ G.IsUnbalanced {a, b, c, d} ∧ G.anchorLCA {a, b, c, d} = W := by
  have hH := hG.binary.1
  obtain ⟨hW₁H, hW₁W, -⟩ := mem_childClusters.1 hW₁
  obtain ⟨hW₂H, hW₂W, -⟩ := mem_childClusters.1 hW₂
  have hdisj := hH.disjoint_of_mem_childClusters hW₁ hW₂ hne
  have haW₂ : a ∉ W₂ := disjoint_left.1 hdisj ha
  have hbW₂ : b ∉ W₂ := disjoint_left.1 hdisj hb
  have hcW₁ : c ∉ W₁ := disjoint_right.1 hdisj hc
  have hdW₁ : d ∉ W₁ := disjoint_right.1 hdisj hd
  have haW := hW₁W.subset ha
  have hbW := hW₁W.subset hb
  have hcW := hW₂W.subset hc
  have hdW := hW₂W.subset hd
  have hac : a ≠ c := fun h => hcW₁ (h ▸ ha)
  have had : a ≠ d := fun h => hdW₁ (h ▸ ha)
  have hbc : b ≠ c := fun h => hcW₁ (h ▸ hb)
  have hbd : b ≠ d := fun h => hdW₁ (h ▸ hb)
  have hlca2 : G.lcaOf {a, c} = W := hH.lca_pair_eq_of_mem_childClusters hW hW₁ hW₂ hne ha hc
  have hlca3 : G.lcaOf {a, b, c} = W := by
    refine (hH.lca_eq_iff (insert_nonempty _ _)).2 ⟨hW, ?_, fun D hD hsub => ?_⟩
    · simp [insert_subset_iff, haW, hbW, hcW]
    · rw [← hlca2]
      exact lca_subset hD ((by simp [insert_subset_iff] : ({a, c} : Finset (Fin G.m)) ⊆
        {a, b, c}).trans hsub)
  have hP₁ : G.lcaOf {a, b} ⊆ W₁ := lca_subset hW₁H (by simp [insert_subset_iff, ha, hb])
  have hP₂ : G.lcaOf {c, d} ⊆ W₂ := lca_subset hW₂H (by simp [insert_subset_iff, hc, hd])
  have hP₁H : G.lcaOf {a, b} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
  have hP₂H : G.lcaOf {c, d} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
  have haP : a ∈ G.lcaOf {a, b} := subset_lca _ _ (by simp)
  have hbP : b ∈ G.lcaOf {a, b} := subset_lca _ _ (by simp)
  have hcP : c ∈ G.lcaOf {c, d} := subset_lca _ _ (by simp)
  have hdP : d ∈ G.lcaOf {c, d} := subset_lca _ _ (by simp)
  have hcP' : c ∉ G.lcaOf {a, b} := fun h => hcW₁ (hP₁ h)
  have hdP' : d ∉ G.lcaOf {a, b} := fun h => hdW₁ (hP₁ h)
  have haP' : a ∉ G.lcaOf {c, d} := fun h => haW₂ (hP₂ h)
  have hbP' : b ∉ G.lcaOf {c, d} := fun h => hbW₂ (hP₂ h)
  have hP₁Q : G.lcaOf {a, b} ∩ {a, b, c, d} = {a, b} := by
    rw [quartets_inter_four]
    simp [filter_insert, filter_singleton, haP, hbP, hcP', hdP']
  have hP₂Q : G.lcaOf {c, d} ∩ {a, b, c, d} = {c, d} := by
    rw [quartets_inter_four]
    simp [filter_insert, filter_singleton, hcP, hdP, haP', hbP']
  have hres : G.restrict {a, b, c, d} = {{a, b, c, d}, {a, b}, {c, d}, {a}, {b}, {c}, {d}} := by
    ext T
    rw [quartets_mem_restrict]
    constructor
    · rintro ⟨C, hC, hCne, rfl⟩
      rw [quartets_inter_four] at hCne ⊢
      by_cases hWC : W ⊆ C
      · simp [filter_insert, filter_singleton, hWC haW, hWC hbW, hWC hcW, hWC hdW]
      · rcases hH.2.2.2 C hC W hW with hCW | hWC' | hCW
        · rcases quartets_subset_or_subset hG hW hW₁ hW₂ hne hC
            (ssubset_of_subset_not_subset hCW hWC) with h | h
          · have hcC : c ∉ C := fun x => hcW₁ (h x)
            have hdC : d ∉ C := fun x => hdW₁ (h x)
            by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;>
              simp [filter_insert, filter_singleton, haC, hbC, hcC, hdC] at hCne ⊢
          · have haC : a ∉ C := fun x => haW₂ (h x)
            have hbC : b ∉ C := fun x => hbW₂ (h x)
            by_cases hcC : c ∈ C <;> by_cases hdC : d ∈ C <;>
              simp [filter_insert, filter_singleton, haC, hbC, hcC, hdC] at hCne ⊢
        · exact absurd hWC' hWC
        · have haC : a ∉ C := fun x => disjoint_left.1 hCW x haW
          have hbC : b ∉ C := fun x => disjoint_left.1 hCW x hbW
          have hcC : c ∉ C := fun x => disjoint_left.1 hCW x hcW
          have hdC : d ∉ C := fun x => disjoint_left.1 hCW x hdW
          simp [filter_insert, filter_singleton, haC, hbC, hcC, hdC] at hCne
    · intro hT
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨univ, hH.1, by simp, univ_inter _⟩
      · exact ⟨G.lcaOf {a, b}, hP₁H, ⟨a, mem_inter.2 ⟨haP, by simp⟩⟩, hP₁Q⟩
      · exact ⟨G.lcaOf {c, d}, hP₂H, ⟨c, mem_inter.2 ⟨hcP, by simp⟩⟩, hP₂Q⟩
      all_goals exact ⟨_, hH.2.1 _, by simp, singleton_inter_of_mem (by simp)⟩
  have hanch : G.anchors {a, b, c, d} = {G.lcaOf {a, b}, G.lcaOf {c, d}} := by
    ext U
    rw [quartets_mem_anchors_iff hG, hres]
    constructor
    · rintro ⟨T, hT, hT2, hTQ, rfl⟩
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hTQ
      · simp
      · simp
      all_goals simp at hT2
    · intro hU
      simp only [mem_insert, mem_singleton] at hU
      rcases hU with rfl | rfl
      · refine ⟨{a, b}, by simp, by rw [card_pair hab], fun h => ?_, rfl⟩
        have : c ∈ ({a, b} : Finset (Fin G.m)) := by rw [h]; simp
        simp [hac.symm, hbc.symm] at this
      · refine ⟨{c, d}, by simp, by rw [card_pair hcd], fun h => ?_, rfl⟩
        have : a ∈ ({c, d} : Finset (Fin G.m)) := by rw [h]; simp
        simp [hac, had] at this
  refine ⟨hlca3, hP₁, hP₂, hP₁Q, hP₂Q, hres, hanch, ?_, ?_⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [hanch, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv.ne rfl
    · exact disjoint_left.1 hdisj ha (hP₂ (huv.subset haP))
    · exact disjoint_left.1 hdisj (hP₁ (huv.subset hcP)) hc
    · exact huv.ne rfl
  · rw [anchorLCA, hanch, sup_insert, sup_singleton, id, id]
    refine (hH.lca_eq_iff ⟨a, mem_union_left _ haP⟩).2 ⟨hW,
      union_subset (hP₁.trans hW₁W.subset) (hP₂.trans hW₂W.subset), fun D hD hsub => ?_⟩
    rw [← hlca2]
    exact lca_subset hD (by
      simp [insert_subset_iff, hsub (mem_union_left _ haP), hsub (mem_union_right _ hcP)])

omit [Fintype X] in
/-- **The shape of a quartet.** Every quartet `Q` of a tagged tree can be written `{a, b, c, d}`
with `a, b` below one child `W₁` of a node `W` and `c` below the other child `W₂`, and either `d`
outside `W` (the unbalanced topology) or `d ≠ c` below `W₂` (the balanced topology). Here `W` is
the least common ancestor of `Q` in the balanced case, and of the three genes of `Q` below the child
of `lca Q` that holds three of them in the unbalanced case. -/
theorem quartets_exists_config (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    ∃ W W₁ W₂ : Finset (Fin G.m), ∃ a b c d : Fin G.m, Q = {a, b, c, d} ∧ W ∈ G.clusters ∧
      W₁ ∈ childClusters G.clusters W ∧ W₂ ∈ childClusters G.clusters W ∧ W₁ ≠ W₂ ∧ a ≠ b ∧
      a ∈ W₁ ∧ b ∈ W₁ ∧ c ∈ W₂ ∧ (d ∉ W ∨ (c ≠ d ∧ d ∈ W₂)) := by
  have hH := hG.binary.1
  -- a set of at least two genes is split by the two children of its least common ancestor
  have split : ∀ Y : Finset (Fin G.m), 2 ≤ #Y → ∃ L₁ L₂,
      L₁ ∈ childClusters G.clusters (G.lcaOf Y) ∧ L₂ ∈ childClusters G.clusters (G.lcaOf Y) ∧
      L₁ ≠ L₂ ∧ (∀ y ∈ Y, y ∈ L₁ ∨ y ∈ L₂) ∧ #(Y ∩ L₁) + #(Y ∩ L₂) = #Y ∧
      0 < #(Y ∩ L₁) ∧ 0 < #(Y ∩ L₂) := by
    intro Y hY
    have hYne : Y.Nonempty := card_pos.1 (by omega)
    have hL := hH.lca_mem hYne
    obtain ⟨y, hy⟩ := hYne
    obtain ⟨L₁, hL₁, -⟩ :=
      hH.exists_mem_childClusters (hY.trans (card_le_card (subset_lca _ _))) (subset_lca _ _ hy)
    obtain ⟨L₂, hne, hch⟩ := quartets_childClusters_eq hG hL hL₁
    have hL₂ : L₂ ∈ childClusters G.clusters (G.lcaOf Y) := by rw [hch]; simp
    have hmem : ∀ y ∈ Y, y ∈ L₁ ∨ y ∈ L₂ := fun y hy =>
      quartets_mem_or_mem hG hL hL₁ hL₂ hne.symm (subset_lca _ _ hy)
    refine ⟨L₁, L₂, hL₁, hL₂, hne.symm, hmem, ?_, ?_, ?_⟩
    · rw [← card_union_of_disjoint
        (Disjoint.mono inter_subset_right inter_subset_right
          (hH.disjoint_of_mem_childClusters hL₁ hL₂ hne.symm))]
      congr 1
      ext y
      simp only [mem_union, mem_inter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hy
        rcases hmem y hy with h | h
        exacts [Or.inl ⟨hy, h⟩, Or.inr ⟨hy, h⟩]
    · rw [inter_comm]
      exact card_pos.2 (quartets_inter_nonempty_of_mem_childClusters_lca hG ⟨y, hy⟩ hL₁)
    · rw [inter_comm]
      exact card_pos.2 (quartets_inter_nonempty_of_mem_childClusters_lca hG ⟨y, hy⟩ hL₂)
  obtain ⟨R₁, R₂, hR₁, hR₂, hRne, hmemR, hsumR, h1R, h2R⟩ := split Q (by omega)
  have hR := hH.lca_mem (card_pos.1 (by omega : 0 < #Q))
  have hdisjR := hH.disjoint_of_mem_childClusters hR₁ hR₂ hRne
  -- three genes below one child of `lca Q` and one below the other: the unbalanced topology
  have three : ∀ A B : Finset (Fin G.m), A ∈ G.clusters → Disjoint A B →
      (∀ x ∈ Q, x ∈ A ∨ x ∈ B) → #(Q ∩ A) = 3 → #(Q ∩ B) = 1 →
      ∃ W W₁ W₂ : Finset (Fin G.m), ∃ a b c d : Fin G.m, Q = {a, b, c, d} ∧ W ∈ G.clusters ∧
        W₁ ∈ childClusters G.clusters W ∧ W₂ ∈ childClusters G.clusters W ∧ W₁ ≠ W₂ ∧ a ≠ b ∧
        a ∈ W₁ ∧ b ∈ W₁ ∧ c ∈ W₂ ∧ (d ∉ W ∨ (c ≠ d ∧ d ∈ W₂)) := by
    intro A B hA hAB hmemAB hA3 hB1
    obtain ⟨d, hdB⟩ := card_eq_one.1 hB1
    obtain ⟨S₁, S₂, hS₁, hS₂, hSne, hmemS, hsumS, h1S, h2S⟩ := split (Q ∩ A) (by omega)
    have hS := hH.lca_mem (T := Q ∩ A) (card_pos.1 (by omega))
    have hSA : G.lcaOf (Q ∩ A) ⊆ A := lca_subset hA inter_subset_right
    have hdQ : d ∈ Q ∩ B := by rw [hdB]; exact mem_singleton_self d
    have hdS : d ∉ G.lcaOf (Q ∩ A) := fun h => disjoint_left.1 hAB (hSA h) (mem_inter.1 hdQ).2
    have two : ∀ S₁ S₂, S₁ ∈ childClusters G.clusters (G.lcaOf (Q ∩ A)) →
        S₂ ∈ childClusters G.clusters (G.lcaOf (Q ∩ A)) → S₁ ≠ S₂ →
        (∀ y ∈ Q ∩ A, y ∈ S₁ ∨ y ∈ S₂) → #(Q ∩ A ∩ S₁) = 2 → #(Q ∩ A ∩ S₂) = 1 →
        ∃ W W₁ W₂ : Finset (Fin G.m), ∃ a b c d : Fin G.m, Q = {a, b, c, d} ∧
          W ∈ G.clusters ∧ W₁ ∈ childClusters G.clusters W ∧
          W₂ ∈ childClusters G.clusters W ∧ W₁ ≠ W₂ ∧ a ≠ b ∧ a ∈ W₁ ∧ b ∈ W₁ ∧ c ∈ W₂ ∧
          (d ∉ W ∨ (c ≠ d ∧ d ∈ W₂)) := by
      intro S₁ S₂ hS₁ hS₂ hSne hmemS h2 h1
      obtain ⟨a, b, hab, hab'⟩ := card_eq_two.1 h2
      obtain ⟨c, hc'⟩ := card_eq_one.1 h1
      have ha : a ∈ Q ∩ A ∩ S₁ := by rw [hab']; simp
      have hb : b ∈ Q ∩ A ∩ S₁ := by rw [hab']; simp
      have hc : c ∈ Q ∩ A ∩ S₂ := by rw [hc']; simp
      refine ⟨G.lcaOf (Q ∩ A), S₁, S₂, a, b, c, d, ?_, hS, hS₁, hS₂, hSne, hab,
        (mem_inter.1 ha).2, (mem_inter.1 hb).2, (mem_inter.1 hc).2, Or.inl hdS⟩
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        rcases hmemAB x hx with hxA | hxB
        · rcases hmemS x (mem_inter.2 ⟨hx, hxA⟩) with h | h
          · have : x ∈ Q ∩ A ∩ S₁ := mem_inter.2 ⟨mem_inter.2 ⟨hx, hxA⟩, h⟩
            rw [hab', mem_insert, mem_singleton] at this
            tauto
          · have : x ∈ Q ∩ A ∩ S₂ := mem_inter.2 ⟨mem_inter.2 ⟨hx, hxA⟩, h⟩
            rw [hc', mem_singleton] at this
            tauto
        · have : x ∈ Q ∩ B := mem_inter.2 ⟨hx, hxB⟩
          rw [hdB, mem_singleton] at this
          tauto
      · rintro (rfl | rfl | rfl | rfl)
        · exact (mem_inter.1 (mem_inter.1 ha).1).1
        · exact (mem_inter.1 (mem_inter.1 hb).1).1
        · exact (mem_inter.1 (mem_inter.1 hc).1).1
        · exact (mem_inter.1 hdQ).1
    rcases (by omega : (#(Q ∩ A ∩ S₁) = 2 ∧ #(Q ∩ A ∩ S₂) = 1) ∨
        (#(Q ∩ A ∩ S₁) = 1 ∧ #(Q ∩ A ∩ S₂) = 2)) with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · exact two S₁ S₂ hS₁ hS₂ hSne hmemS h2 h1
    · exact two S₂ S₁ hS₂ hS₁ hSne.symm (fun y hy => (hmemS y hy).symm) h2 h1
  rcases (by omega : #(Q ∩ R₁) = 2 ∨ (#(Q ∩ R₁) = 3 ∧ #(Q ∩ R₂) = 1) ∨
      (#(Q ∩ R₁) = 1 ∧ #(Q ∩ R₂) = 3)) with h | ⟨h3, h1⟩ | ⟨h1, h3⟩
  · obtain ⟨a, b, hab, hab'⟩ := card_eq_two.1 h
    obtain ⟨c, d, hcd, hcd'⟩ := card_eq_two.1 (by omega : #(Q ∩ R₂) = 2)
    have ha : a ∈ Q ∩ R₁ := by rw [hab']; simp
    have hb : b ∈ Q ∩ R₁ := by rw [hab']; simp
    have hc : c ∈ Q ∩ R₂ := by rw [hcd']; simp
    have hd : d ∈ Q ∩ R₂ := by rw [hcd']; simp
    refine ⟨G.lcaOf Q, R₁, R₂, a, b, c, d, ?_, hR, hR₁, hR₂, hRne, hab, (mem_inter.1 ha).2,
      (mem_inter.1 hb).2, (mem_inter.1 hc).2, Or.inr ⟨hcd, (mem_inter.1 hd).2⟩⟩
    ext x
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      rcases hmemR x hx with h | h
      · have : x ∈ Q ∩ R₁ := mem_inter.2 ⟨hx, h⟩
        rw [hab', mem_insert, mem_singleton] at this
        tauto
      · have : x ∈ Q ∩ R₂ := mem_inter.2 ⟨hx, h⟩
        rw [hcd', mem_insert, mem_singleton] at this
        tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact (mem_inter.1 ha).1
      · exact (mem_inter.1 hb).1
      · exact (mem_inter.1 hc).1
      · exact (mem_inter.1 hd).1
  · exact three R₁ R₂ (mem_childClusters.1 hR₁).1 hdisjR hmemR h3 h1
  · exact three R₂ R₁ (mem_childClusters.1 hR₂).1 hdisjR.symm
      (fun x hx => (hmemR x hx).symm) h3 h1

omit [Fintype X] in
/-- **The anchors** (`mm:anchors`, "Notations and Definitions"). The subtree of a binary rooted tree
spanned by a quartet `Q` has exactly two nodes of degree three, the anchors of `Q`. -/
theorem card_anchors (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    #(G.anchors Q) = 2 := by
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG hQ
  rcases hd with hd | ⟨hcd, hd⟩
  · obtain ⟨-, hP, -, -, hanch, -⟩ := quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd
    rw [hanch, card_pair]
    intro h
    exact not_subset_of_ssubset (mem_childClusters.1 hW₁).2.1 (h ▸ hP)
  · obtain ⟨-, -, hP₂, -, -, -, hanch, -⟩ :=
      quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd
    rw [hanch, card_pair]
    intro h
    have : a ∈ G.lcaOf {c, d} := h ▸ subset_lca _ _ (by simp)
    exact disjoint_left.1 (hG.binary.1.disjoint_of_mem_childClusters hW₁ hW₂ hne) ha (hP₂ this)

omit [Fintype X] in
/-- **The two topologies** (`mm:topologies`, "Notations and Definitions"). Up to the names of its
genes, the rooted tree `G|Q` that a binary rooted tree induces on a quartet `Q = {a, b, c, d}` is the
unbalanced `(((a, b), c), d)`, when one anchor descends from the other (`Q ◁ G`), or the balanced
`((a, b), (c, d))`, otherwise (`Q ⊥ G`). -/
theorem topologies (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    (G.IsUnbalanced Q ∧ ∃ a b c d, Q = {a, b, c, d} ∧
        G.restrict Q = {Q, {a, b, c}, {a, b}, {a}, {b}, {c}, {d}}) ∨
      (¬ G.IsUnbalanced Q ∧ ∃ a b c d, Q = {a, b, c, d} ∧
        G.restrict Q = {Q, {a, b}, {c, d}, {a}, {b}, {c}, {d}}) := by
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG hQ
  rcases hd with hd | ⟨hcd, hd⟩
  · obtain ⟨-, -, -, hres, -, hunb, -⟩ := quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd
    exact Or.inl ⟨hunb, a, b, c, d, rfl, hres⟩
  · obtain ⟨-, -, -, -, -, hres, -, hnot, -⟩ :=
      quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd
    exact Or.inr ⟨hnot, a, b, c, d, rfl, hres⟩

omit [Fintype X] in
/-- Four genes `a, b, c, d` with `#{a, b, c, d} = 4` are pairwise different. -/
theorem quartets_ne_of_card_eq_four {α : Type*} [DecidableEq α] {a b c d : α}
    (h : #({a, b, c, d} : Finset α) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key : ∀ s : Finset α, ({a, b, c, d} : Finset α) ⊆ s → #s ≤ 3 → False := fun s hs h3 => by
    have := card_le_card hs
    omega
  refine ⟨fun e => key {b, c, d} ?_ card_le_three, fun e => key {a, b, d} ?_ card_le_three,
    fun e => key {a, b, c} ?_ card_le_three, fun e => key {a, b, d} ?_ card_le_three,
    fun e => key {a, b, c} ?_ card_le_three, fun e => key {a, b, c} ?_ card_le_three⟩ <;>
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [e]

omit [Fintype X] in
/-- The least common ancestor of three genes `x, y, z` is that of `x, z` or that of `y, z`: these
two clusters both hold `z`, so one holds the other, and the larger holds all three genes. -/
theorem quartets_lca_triple (hG : G.IsTagged) (x y z : Fin G.m) :
    G.lcaOf {x, y, z} = G.lcaOf {x, z} ∨ G.lcaOf {x, y, z} = G.lcaOf {y, z} := by
  have hH := hG.binary.1
  have h₁ := hH.lca_mem (T := {x, z}) (insert_nonempty _ _)
  have h₂ := hH.lca_mem (T := {y, z}) (insert_nonempty _ _)
  have hx₁ : x ∈ G.lcaOf {x, z} := subset_lca _ _ (by simp)
  have hz₁ : z ∈ G.lcaOf {x, z} := subset_lca _ _ (by simp)
  have hy₂ : y ∈ G.lcaOf {y, z} := subset_lca _ _ (by simp)
  have hz₂ : z ∈ G.lcaOf {y, z} := subset_lca _ _ (by simp)
  rcases hH.subset_or_subset_of_mem h₁ h₂ hz₁ hz₂ with h | h
  · refine Or.inr (Subset.antisymm (lca_subset h₂ ?_) (lca_mono _ (subset_insert _ _)))
    simp [insert_subset_iff, h hx₁, hy₂, hz₂]
  · refine Or.inl (Subset.antisymm (lca_subset h₁ ?_)
      (lca_mono _ (insert_subset_insert _ (subset_insert _ _))))
    simp [insert_subset_iff, hx₁, h hy₂, hz₁]

omit [Fintype X] in
/-- The least common ancestor of three genes of a quartet `{a, b, c, d}` is the least common
ancestor of `x ∈ {a, b}` and `y ∈ {c, d}`. -/
theorem quartets_lca_eq_of_triple (hG : G.IsTagged) {a b c d : Fin G.m}
    (hQ : #({a, b, c, d} : Finset (Fin G.m)) = 4) {T : Finset (Fin G.m)}
    (hTQ : T ⊆ {a, b, c, d}) (hT : #T = 3) :
    ∃ x ∈ ({a, b} : Finset (Fin G.m)), ∃ y ∈ ({c, d} : Finset (Fin G.m)),
      G.lcaOf T = G.lcaOf {x, y} := by
  obtain ⟨t, htQ, htT⟩ := exists_mem_notMem_of_card_lt_card (s := T)
    (t := ({a, b, c, d} : Finset (Fin G.m))) (by omega)
  have sub : ∀ S : Finset (Fin G.m), #S ≤ 3 →
      (∀ x ∈ ({a, b, c, d} : Finset (Fin G.m)), x ≠ t → x ∈ S) → T = S := fun S hS h =>
    eq_of_subset_of_card_le (fun x hx => h x (hTQ hx) fun e => htT (e ▸ hx)) (hT ▸ hS)
  simp only [mem_insert, mem_singleton] at htQ
  rcases htQ with h | h | h | h
  · rw [sub {c, d, b} card_le_three fun x hx hxt => by
      rw [h] at hxt; simp only [mem_insert, mem_singleton] at hx ⊢; tauto]
    rcases quartets_lca_triple hG c d b with h' | h'
    · exact ⟨b, by simp, c, by simp, h'.trans (by rw [pair_comm])⟩
    · exact ⟨b, by simp, d, by simp, h'.trans (by rw [pair_comm])⟩
  · rw [sub {c, d, a} card_le_three fun x hx hxt => by
      rw [h] at hxt; simp only [mem_insert, mem_singleton] at hx ⊢; tauto]
    rcases quartets_lca_triple hG c d a with h' | h'
    · exact ⟨a, by simp, c, by simp, h'.trans (by rw [pair_comm])⟩
    · exact ⟨a, by simp, d, by simp, h'.trans (by rw [pair_comm])⟩
  · rw [sub {a, b, d} card_le_three fun x hx hxt => by
      rw [h] at hxt; simp only [mem_insert, mem_singleton] at hx ⊢; tauto]
    rcases quartets_lca_triple hG a b d with h' | h'
    · exact ⟨a, by simp, d, by simp, h'⟩
    · exact ⟨b, by simp, d, by simp, h'⟩
  · rw [sub {a, b, c} card_le_three fun x hx hxt => by
      rw [h] at hxt; simp only [mem_insert, mem_singleton] at hx ⊢; tauto]
    rcases quartets_lca_triple hG a b c with h' | h'
    · exact ⟨a, by simp, c, by simp, h'⟩
    · exact ⟨b, by simp, c, by simp, h'⟩

omit [Fintype X] in
/-- On a quartet `Q` with topology `ab|cd` (a cluster meets `Q` in `{a, b}` or in `{c, d}`), the
least common ancestor of `a` and `c` is that of three genes of `Q`: it holds `b` or `d`. -/
theorem quartets_lca_cross (hG : G.IsTagged) {Q : Finset (Fin G.m)} {a b c d : Fin G.m}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hcd : c ≠ d)
    (htop : ∃ C ∈ G.clusters, C ∩ Q = {a, b} ∨ C ∩ Q = {c, d}) :
    ∃ T ⊆ Q, #T = 3 ∧ G.lcaOf T = G.lcaOf {a, c} := by
  have hH := hG.binary.1
  have hL := hH.lca_mem (T := {a, c}) (insert_nonempty _ _)
  have haL : a ∈ G.lcaOf {a, c} := subset_lca _ _ (by simp)
  have hcL : c ∈ G.lcaOf {a, c} := subset_lca _ _ (by simp)
  have triple : ∀ z ∈ Q, z ∈ G.lcaOf {a, c} → z ≠ a → z ≠ c →
      ∃ T ⊆ Q, #T = 3 ∧ G.lcaOf T = G.lcaOf {a, c} := by
    intro z hz hzL hza hzc
    refine ⟨{a, c, z}, by simp [insert_subset_iff, ha, hc, hz],
      card_eq_three.2 ⟨a, c, z, hac, hza.symm, hzc.symm, rfl⟩, Subset.antisymm ?_
        (lca_mono _ (by simp [insert_subset_iff]))⟩
    exact lca_subset hL (by simp [insert_subset_iff, haL, hcL, hzL])
  by_cases hbL : b ∈ G.lcaOf {a, c}
  · exact triple b hb hbL hab.symm hbc
  by_cases hdL : d ∈ G.lcaOf {a, c}
  · exact triple d hd hdL had.symm hcd.symm
  exfalso
  obtain ⟨C, hC, hCQ | hCQ⟩ := htop
  · have haC : a ∈ C := (mem_inter.1 (by rw [hCQ]; simp : a ∈ C ∩ Q)).1
    have hbC : b ∈ C := (mem_inter.1 (by rw [hCQ]; simp : b ∈ C ∩ Q)).1
    have hcC : c ∉ C := fun h => by
      have : c ∈ C ∩ Q := mem_inter.2 ⟨h, hc⟩
      rw [hCQ] at this
      simp [hac.symm, hbc.symm] at this
    rcases hH.subset_or_subset_of_mem hC hL haC haL with h | h
    · exact hbL (h hbC)
    · exact hcC (h hcL)
  · have hcC : c ∈ C := (mem_inter.1 (by rw [hCQ]; simp : c ∈ C ∩ Q)).1
    have hdC : d ∈ C := (mem_inter.1 (by rw [hCQ]; simp : d ∈ C ∩ Q)).1
    have haC : a ∉ C := fun h => by
      have : a ∈ C ∩ Q := mem_inter.2 ⟨h, ha⟩
      rw [hCQ] at this
      simp [hac, had] at this
    rcases hH.subset_or_subset_of_mem hC hL hcC hcL with h | h
    · exact hdL (h hdC)
    · exact haC (h haL)

omit [Fintype X] in
/-- **Definition 2, its second form** (`def2:equiv`). A quartet with topology `ab|cd` on `G` (some
node of `G` holds exactly `a, b`, or exactly `c, d`, of the quartet) is an SQ exactly when its genes
are in four different species and the least common ancestor of either `a` or `b` with either `c` or
`d` is tagged as a speciation. -/
theorem isSQ_iff (hG : G.IsTagged) {a b c d : Fin G.m} (hQ : #({a, b, c, d} : Finset (Fin G.m)) = 4)
    (htop : ∃ C ∈ G.clusters, C ∩ {a, b, c, d} = {a, b} ∨ C ∩ {a, b, c, d} = {c, d}) :
    G.IsSQ {a, b, c, d} ↔ #(G.species {a, b, c, d}) = 4 ∧
      ∀ x ∈ ({a, b} : Finset (Fin G.m)), ∀ y ∈ ({c, d} : Finset (Fin G.m)),
        G.spec (G.lcaOf {x, y}) = true := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := quartets_ne_of_card_eq_four hQ
  have ha : a ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hb : b ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hc : c ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hd : d ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  -- each least common ancestor of `x ∈ {a, b}` and `y ∈ {c, d}` is that of three genes
  have cross : ∀ x ∈ ({a, b} : Finset (Fin G.m)), ∀ y ∈ ({c, d} : Finset (Fin G.m)),
      ∃ T ⊆ {a, b, c, d}, #T = 3 ∧ G.lcaOf T = G.lcaOf {x, y} := by
    intro x hx y hy
    obtain ⟨C, hC, hCQ⟩ := htop
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
    · exact quartets_lca_cross hG ha hb hc hd hab hac had hbc hcd ⟨C, hC, hCQ⟩
    · exact quartets_lca_cross hG ha hb hd hc hab had hac hbd hcd.symm
        ⟨C, hC, by rwa [pair_comm d c]⟩
    · exact quartets_lca_cross hG hb ha hc hd hab.symm hbc hbd hac hcd
        ⟨C, hC, by rwa [pair_comm b a]⟩
    · exact quartets_lca_cross hG hb ha hd hc hab.symm hbd hbc had hcd.symm
        ⟨C, hC, by rwa [pair_comm b a, pair_comm d c]⟩
  constructor
  · rintro ⟨-, hs, hT⟩
    refine ⟨hs, fun x hx y hy => ?_⟩
    obtain ⟨T, hTQ, hT3, hTe⟩ := cross x hx y hy
    rw [← hTe]
    exact hT T hTQ hT3
  · rintro ⟨hs, hxy⟩
    refine ⟨hQ, hs, fun T hTQ hT3 => ?_⟩
    obtain ⟨x, hx, y, hy, he⟩ := quartets_lca_eq_of_triple hG hQ hTQ hT3
    rw [he]
    exact hxy x hx y hy

omit [Fintype X] in
/-- All the genes of a quartet but at most one are below its anchor LCA, which is a node. -/
theorem quartets_mem_anchorLCA (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    G.anchorLCA Q ∈ G.clusters ∧ ∃ e ∈ Q, ∀ x ∈ Q, x ≠ e → x ∈ G.anchorLCA Q := by
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG hQ
  have h₁ := (mem_childClusters.1 hW₁).2.1.subset
  have h₂ := (mem_childClusters.1 hW₂).2.1.subset
  rcases hd with hd | ⟨hcd, hd⟩
  · rw [(quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd).2.2.2.2.2.2]
    refine ⟨hW, d, by simp, fun x hx hxd => ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [h₁ ha, h₁ hb, h₂ hc, absurd rfl hxd]
  · rw [(quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd).2.2.2.2.2.2.2.2]
    refine ⟨hW, d, by simp, fun x hx _ => ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [h₁ ha, h₁ hb, h₂ hc, h₂ hd]

omit [Fintype X] in
/-- **Proposition 1, the unbalanced case: the gene `d`.** Let `a, b` be genes of an SQ
`{a, b, c, d}` below a node `W`, and `d` a gene outside `W` (as in the unbalanced topology at `W`).
Then no gene in the species of `d` is below `W`. The least common ancestor `u` of `a, b, d`, which
is that of `W` and `d`, is a speciation; `W` is below the child `u₁` of `u` on its side, and `d`
below the other child `u₂`; the species below `u₁` and `u₂` are disjoint. -/
theorem quartets_not_mem_of_label_eq (hG : G.IsTagged) {W : Finset (Fin G.m)} {a b c d : Fin G.m}
    (hW : W ∈ G.clusters) (hab : a ≠ b) (haW : a ∈ W) (hbW : b ∈ W) (hd : d ∉ W)
    (hQ : G.IsSQ {a, b, c, d}) {x : Fin G.m} (hx : G.label x = G.label d) : x ∉ W := by
  have hH := hG.binary.1
  have had : a ≠ d := fun h => hd (h ▸ haW)
  have hbd : b ≠ d := fun h => hd (h ▸ hbW)
  -- `u`, the least common ancestor of `a, b, d`, is a speciation
  have hu := hH.lca_mem (T := {a, b, d}) (insert_nonempty _ _)
  have hus : G.spec (G.lcaOf {a, b, d}) = true :=
    hQ.2.2 {a, b, d} (by simp [insert_subset_iff]) (card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩)
  have hau : a ∈ G.lcaOf {a, b, d} := subset_lca _ _ (by simp)
  have hdu : d ∈ G.lcaOf {a, b, d} := subset_lca _ _ (by simp)
  -- `W` is strictly below `u`
  have hWu : W ⊂ G.lcaOf {a, b, d} := by
    rcases hH.subset_or_subset_of_mem hW hu haW hau with h | h
    · refine ssubset_of_subset_of_ne h fun e => hd ?_
      rw [e]
      exact hdu
    · exact absurd (h hdu) hd
  -- `u₁`, the child of `u` above `W`, and the other child `u₂`, above `d`
  obtain ⟨u₁, hu₁, hWu₁⟩ := hH.exists_mem_childClusters_superset hW hWu
  obtain ⟨u₂, hu₂₁, hch⟩ := quartets_childClusters_eq hG hu hu₁
  have hu₂ : u₂ ∈ childClusters G.clusters (G.lcaOf {a, b, d}) := by rw [hch]; simp
  have hdu₂ : d ∈ u₂ := by
    refine (quartets_mem_or_mem hG hu hu₁ hu₂ hu₂₁.symm hdu).resolve_left fun hdu₁ => ?_
    obtain ⟨hu₁H, hu₁u, -⟩ := mem_childClusters.1 hu₁
    exact not_subset_of_ssubset hu₁u
      (lca_subset hu₁H (by simp [insert_subset_iff, hWu₁ haW, hWu₁ hbW, hdu₁]))
  intro hxW
  have h₁ : G.label d ∈ G.species u₁ := by
    rw [← hx]
    exact mem_image_of_mem _ (hWu₁ hxW)
  exact disjoint_left.1 (quartets_disjoint_species hG hu hus hu₁ hu₂ hu₂₁.symm) h₁
    (mem_image_of_mem _ hdu₂)

omit [Fintype X] in
/-- **The proof of Proposition 1** (`prop1`). Let `{a, b, c, d}` and `Q₂` be equivalent SQs, where `a, b`
are below one child `W₁` of a node `W`, `c` below the other child `W₂`, and `d` outside `W`
(unbalanced) or below `W₂` (balanced), so that `W` is the anchor LCA of both. The genes
`a', b', c', d'` of `Q₂` in the species of `a, b, c, d` are placed in the same way: `a', b'` below
`W₁`, `c'` below `W₂`, and `d'` outside `W` or below `W₂`, as `d` is.

`W`, the least common ancestor of three or four genes of the SQ, is a speciation, so the species
below `W₁` and below `W₂` are disjoint; a gene of `Q₂` below `W` is then below `W₁` or `W₂` as the
gene of the same species in `{a, b, c, d}` is. In the unbalanced case, `d'` is not below `W`
(`quartets_not_mem_of_label_eq`), and the other three genes of `Q₂` are below its anchor LCA `W`.
In the balanced case, all four genes of `Q₂` are below `W`: otherwise `Q₂` has the unbalanced
topology at `W` with a gene `d''` outside `W`, and the unbalanced case applied to `Q₂` puts no gene
of the species of `d''` below `W`, while `{a, b, c, d}` has such a gene, below `W`. The supplement
places the genes of `Q₂` without these two arguments (E6 in the report). -/
theorem quartets_equivalent (hG : G.IsTagged) {Q₂ W W₁ W₂ : Finset (Fin G.m)} {a b c d : Fin G.m}
    (h₁ : G.IsSQ {a, b, c, d}) (h₂ : G.IsSQ Q₂) (h : G.Equivalent {a, b, c, d} Q₂)
    (hW : W ∈ G.clusters) (hW₁ : W₁ ∈ childClusters G.clusters W)
    (hW₂ : W₂ ∈ childClusters G.clusters W) (hne : W₁ ≠ W₂) (hab : a ≠ b) (ha : a ∈ W₁)
    (hb : b ∈ W₁) (hc : c ∈ W₂) (hd : d ∉ W ∨ (c ≠ d ∧ d ∈ W₂)) :
    ∃ a' b' c' d' : Fin G.m, Q₂ = {a', b', c', d'} ∧ G.label a' = G.label a ∧
      G.label b' = G.label b ∧ G.label c' = G.label c ∧ G.label d' = G.label d ∧ a' ≠ b' ∧
      a' ∈ W₁ ∧ b' ∈ W₁ ∧ c' ∈ W₂ ∧
      ((d ∉ W ∧ d' ∉ W) ∨ (c ≠ d ∧ d ∈ W₂ ∧ c' ≠ d' ∧ d' ∈ W₂)) := by
  have hW₁W := (mem_childClusters.1 hW₁).2.1.subset
  have hW₂W := (mem_childClusters.1 hW₂).2.1.subset
  -- `W` is the anchor LCA of both quartets, and the least common ancestor of `a, b, c`
  have hw : G.anchorLCA {a, b, c, d} = W ∧ G.lcaOf {a, b, c} = W := by
    rcases hd with hd | ⟨hcd, hd⟩
    · obtain ⟨h3, -, -, -, -, -, hw⟩ := quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd
      exact ⟨hw, h3⟩
    · obtain ⟨h3, -, -, -, -, -, -, -, hw⟩ :=
        quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd
      exact ⟨hw, h3⟩
  have hw₂ : G.anchorLCA Q₂ = W := h.2.symm.trans hw.1
  obtain ⟨-, hac, had, hbc, hbd, hcd⟩ := quartets_ne_of_card_eq_four h₁.1
  -- `W` is a speciation
  have hs : G.spec W = true := by
    rw [← hw.2]
    exact h₁.2.2 {a, b, c} (by simp [insert_subset_iff])
      (card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  -- the species of `a, b, c, d` are different
  have hl : G.label a ≠ G.label b ∧ G.label a ≠ G.label c ∧ G.label a ≠ G.label d ∧
      G.label b ≠ G.label c ∧ G.label b ≠ G.label d ∧ G.label c ≠ G.label d := by
    have h4 := h₁.2.1
    simp only [species, image_insert, image_singleton] at h4
    exact quartets_ne_of_card_eq_four h4
  -- the genes of `Q₂` in the species of `a, b, c, d`
  have hsp : ∀ x ∈ ({a, b, c, d} : Finset (Fin G.m)), ∃ x' ∈ Q₂, G.label x' = G.label x := by
    intro x hx
    have : G.label x ∈ G.species Q₂ := by
      rw [← h.1]
      exact mem_image_of_mem _ hx
    exact mem_image.1 this
  obtain ⟨a', ha'Q, ha'⟩ := hsp a (by simp)
  obtain ⟨b', hb'Q, hb'⟩ := hsp b (by simp)
  obtain ⟨c', hc'Q, hc'⟩ := hsp c (by simp)
  obtain ⟨d', hd'Q, hd'⟩ := hsp d (by simp)
  have hab' : a' ≠ b' := fun e => hl.1 (by rw [← ha', ← hb', e])
  have hac' : a' ≠ c' := fun e => hl.2.1 (by rw [← ha', ← hc', e])
  have had' : a' ≠ d' := fun e => hl.2.2.1 (by rw [← ha', ← hd', e])
  have hbc' : b' ≠ c' := fun e => hl.2.2.2.1 (by rw [← hb', ← hc', e])
  have hbd' : b' ≠ d' := fun e => hl.2.2.2.2.1 (by rw [← hb', ← hd', e])
  have hcd' : c' ≠ d' := fun e => hl.2.2.2.2.2 (by rw [← hc', ← hd', e])
  have hQ₂ : Q₂ = {a', b', c', d'} :=
    (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha'Q, hb'Q, hc'Q, hd'Q])
      (by rw [h₂.1, card_eq_four.2 ⟨a', b', c', d', hab', hac', had', hbc', hbd', hcd', rfl⟩])).symm
  -- a gene of `Q₂` below `W` is below the child of `W` of the gene of `{a, b, c, d}` of its
  -- species
  have side : ∀ {x' y : Fin G.m} {C C' : Finset (Fin G.m)}, C ∈ childClusters G.clusters W →
      C' ∈ childClusters G.clusters W → C ≠ C' → x' ∈ W → y ∈ C → G.label x' = G.label y →
      x' ∈ C := fun hC hC' hCC' hx' hy hxy =>
    quartets_mem_of_label_eq hG hW hs hC hC' hCC' hx' hy hxy
  rcases hd with hd | ⟨hcd₂, hd⟩
  · -- unbalanced: `d'` is outside `W`, and the other genes of `Q₂` are below `W`
    have hd'W : d' ∉ W :=
      quartets_not_mem_of_label_eq hG hW hab (hW₁W ha) (hW₁W hb) hd h₁ hd'
    obtain ⟨-, e, -, he⟩ := quartets_mem_anchorLCA hG h₂.1
    rw [hw₂] at he
    have hin : ∀ x' ∈ Q₂, x' ≠ d' → x' ∈ W := by
      intro x' hx' hxd
      by_contra hxW
      have h1 : x' = e := by_contra fun h' => hxW (he x' hx' h')
      have h2 : d' = e := by_contra fun h' => hd'W (he d' hd'Q h')
      exact hxd (h1.trans h2.symm)
    exact ⟨a', b', c', d', hQ₂, ha', hb', hc', hd', hab',
      side hW₁ hW₂ hne (hin a' ha'Q had') ha ha', side hW₁ hW₂ hne (hin b' hb'Q hbd') hb hb',
      side hW₂ hW₁ hne.symm (hin c' hc'Q hcd') hc hc', Or.inl ⟨hd, hd'W⟩⟩
  · -- balanced: all the genes of `Q₂` are below `W`
    have hQ₁W : ∀ x ∈ ({a, b, c, d} : Finset (Fin G.m)), x ∈ W := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hW₁W ha, hW₁W hb, hW₂W hc, hW₂W hd]
    have hQ₂W : ∀ x' ∈ Q₂, x' ∈ W := by
      obtain ⟨V, V₁, V₂, a'', b'', c'', d'', hQ₂', hV, hV₁, hV₂, hVne, hab'', ha'', hb'', hc'',
        hd''⟩ := quartets_exists_config hG h₂.1
      rw [hQ₂'] at h₂ hw₂ ⊢
      have hV₁V := (mem_childClusters.1 hV₁).2.1.subset
      have hV₂V := (mem_childClusters.1 hV₂).2.1.subset
      rcases hd'' with hd'' | ⟨hcd'', hd''⟩
      · exfalso
        have hVW : V = W :=
          ((quartets_unbalanced hG hV hV₁ hV₂ hVne hab'' ha'' hb'' hc'' hd'').2.2.2.2.2.2).symm.trans
            hw₂
        have : G.label d'' ∈ G.species {a, b, c, d} := by
          rw [h.1, hQ₂']
          exact mem_image_of_mem _ (by simp)
        obtain ⟨x, hx, hxl⟩ := mem_image.1 this
        exact quartets_not_mem_of_label_eq hG hV hab'' (hV₁V ha'') (hV₁V hb'') hd'' h₂ hxl
          (hVW ▸ hQ₁W x hx)
      · have hVW : V = W :=
          ((quartets_balanced hG hV hV₁ hV₂ hVne hab'' ha'' hb'' hcd'' hc''
            hd'').2.2.2.2.2.2.2.2).symm.trans hw₂
        intro x hx
        rw [← hVW]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [hV₁V ha'', hV₁V hb'', hV₂V hc'', hV₂V hd'']
    exact ⟨a', b', c', d', hQ₂, ha', hb', hc', hd', hab',
      side hW₁ hW₂ hne (hQ₂W a' ha'Q) ha ha', side hW₁ hW₂ hne (hQ₂W b' hb'Q) hb hb',
      side hW₂ hW₁ hne.symm (hQ₂W c' hc'Q) hc hc',
      Or.inr ⟨hcd₂, hd, hcd', side hW₂ hW₁ hne.symm (hQ₂W d' hd'Q) hd hd'⟩⟩

omit [Fintype X] in
/-- `Ω(G|Q)` as a rooted tree on species is `G|Q` with each gene replaced by its species. -/
theorem quartets_speciesClusters_eq (Q : Finset (Fin G.m)) :
    G.speciesClusters Q = (G.restrict Q).image G.species := by
  rw [speciesClusters, GeneTree.restrict, image_image]
  rfl

omit [Fintype X] in
/-- When the genes of `Q` are in different species, the sides of the splits of the unrooted tree
`Ω(G|Q)` are the clusters of the rooted tree `Ω(G|Q)` other than `α_G(Q)`, and their complements in
`α_G(Q)`. -/
theorem quartets_geneSides_eq {Q : Finset (Fin G.m)} (hQ : Set.InjOn G.label Q) :
    G.geneSides Q = ((G.speciesClusters Q).erase (G.species Q)) ∪
      ((G.speciesClusters Q).erase (G.species Q)).image (G.species Q \ ·) := by
  have key₁ : ∀ C : Finset (Fin G.m), G.species (C ∩ Q) = G.species Q ↔ Q ⊆ C := by
    intro C
    constructor
    · intro h q hq
      have : G.label q ∈ G.species (C ∩ Q) := by
        rw [h]
        exact mem_image_of_mem _ hq
      obtain ⟨y, hy, hyq⟩ := mem_image.1 this
      rw [← hQ (mem_inter.1 hy).2 hq hyq]
      exact (mem_inter.1 hy).1
    · intro h
      rw [inter_eq_right.2 h]
  have key₂ : ∀ C : Finset (Fin G.m), G.species (Q \ C) = G.species Q \ G.species (C ∩ Q) := by
    intro C
    rw [species, species, species, inter_comm, ← image_sdiff_of_injOn hQ inter_subset_left,
      sdiff_inter_self_left]
  ext s
  simp only [geneSides, speciesClusters, mem_union, mem_image, mem_erase, mem_filter]
  constructor
  · rintro (⟨C, ⟨hC, hne, hQC⟩, rfl⟩ | ⟨C, ⟨hC, hne, hQC⟩, rfl⟩)
    · exact Or.inl ⟨fun e => hQC ((key₁ C).1 e), C, ⟨hC, hne⟩, rfl⟩
    · exact Or.inr ⟨G.species (C ∩ Q), ⟨fun e => hQC ((key₁ C).1 e), C, ⟨hC, hne⟩, rfl⟩,
        (key₂ C).symm⟩
  · rintro (⟨hs, C, ⟨hC, hne⟩, rfl⟩ | ⟨t, ⟨ht, C, ⟨hC, hne⟩, rfl⟩, rfl⟩)
    · exact Or.inl ⟨C, ⟨hC, hne, fun h => hs ((key₁ C).2 h)⟩, rfl⟩
    · exact Or.inr ⟨C, ⟨hC, hne, fun h => ht ((key₁ C).2 h)⟩, key₂ C⟩

omit [Fintype X] in
/-- **Proposition 1** (`prop1`). Equivalent SQs `Q₁`, `Q₂` of a tagged tree have the same tree on
species: `Ω(G|Q₁)` and `Ω(G|Q₂)` are isomorphic. -/
theorem prop1 (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁) (h₂ : G.IsSQ Q₂)
    (h : G.Equivalent Q₁ Q₂) : G.speciesClusters Q₁ = G.speciesClusters Q₂ := by
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG h₁.1
  obtain ⟨a', b', c', d', rfl, la, lb, lc, ld, hab', ha', hb', hc', hd'⟩ :=
    quartets_equivalent hG h₁ h₂ h hW hW₁ hW₂ hne hab ha hb hc hd
  rw [quartets_speciesClusters_eq, quartets_speciesClusters_eq]
  rcases hd' with ⟨hd, hd'⟩ | ⟨hcd, hd, hcd', hd'⟩
  · rw [(quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd).2.2.2.1,
      (quartets_unbalanced hG hW hW₁ hW₂ hne hab' ha' hb' hc' hd').2.2.2.1]
    simp only [image_insert, image_singleton, species, la, lb, lc, ld]
  · rw [(quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd).2.2.2.2.2.1,
      (quartets_balanced hG hW hW₁ hW₂ hne hab' ha' hb' hcd' hc' hd').2.2.2.2.2.1]
    simp only [image_insert, image_singleton, species, la, lb, lc, ld]

omit [Fintype X] in
/-- **Proposition 1, unrooted** (`prop1:unrooted`). Equivalent SQs have the same unrooted topology on
species, so one matches a species tree exactly when the other does. -/
theorem geneSides_eq_of_equivalent (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁)
    (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) : G.geneSides Q₁ = G.geneSides Q₂ := by
  have inj : ∀ {Q : Finset (Fin G.m)}, G.IsSQ Q → Set.InjOn G.label Q := fun hQ =>
    card_image_iff.1 (hQ.2.1.trans hQ.1.symm)
  rw [quartets_geneSides_eq (inj h₁), quartets_geneSides_eq (inj h₂), prop1 hG h₁ h₂ h, h.1]

omit [Fintype X] [DecidableEq X] in
/-- A node does not come before a nonempty node below it in a postorder traversal. -/
theorem quartets_not_postBefore_of_subset {u v : Finset (Fin G.m)} (hv : v.Nonempty)
    (hvu : v ⊆ u) : ¬ G.PostBefore u v := by
  rintro (h | ⟨W, -, -, hu, hv'⟩)
  · exact not_subset_of_ssubset h hvu
  · obtain ⟨x, hx⟩ := hv
    exact (mem_sdiff.1 (hv' hx)).2 (hu (hvu hx))

omit [Fintype X] in
/-- Let `u` and `v` be nonempty sets of genes below the two different children `W₁`, `W₂` of `W`.
Then `u` comes before `v` in a postorder traversal exactly when `W₁` is the left child of `W`. -/
theorem quartets_postBefore_iff (hG : G.IsTagged) {W W₁ W₂ u v : Finset (Fin G.m)}
    (hW : W ∈ G.clusters) (hW₁ : W₁ ∈ childClusters G.clusters W)
    (hW₂ : W₂ ∈ childClusters G.clusters W) (hne : W₁ ≠ W₂) (hu : u ⊆ W₁) (hv : v ⊆ W₂)
    (hune : u.Nonempty) (hvne : v.Nonempty) : G.PostBefore u v ↔ G.left W = W₁ := by
  have hH := hG.binary.1
  have hdisj := hH.disjoint_of_mem_childClusters hW₁ hW₂ hne
  have same : ∀ {V C C' : Finset (Fin G.m)}, C ∈ childClusters G.clusters V →
      C' ∈ childClusters G.clusters V → ∀ {z}, z ∈ C → z ∈ C' → C = C' :=
    fun hC hC' z hzC hzC' => by_contra fun h =>
      disjoint_left.1 (hH.disjoint_of_mem_childClusters hC hC' h) hzC hzC'
  obtain ⟨x, hx⟩ := hune
  obtain ⟨y, hy⟩ := hvne
  constructor
  · rintro (h | ⟨V, hV, hV2, huV, hvV⟩)
    · exact absurd (hv (h.subset hx)) (disjoint_left.1 hdisj (hu hx))
    · have hvV' : v ⊆ V := fun z hz => (mem_sdiff.1 (hvV hz)).1
      have hl := hG.left_mem V hV hV2
      have hxV : x ∈ V := (mem_childClusters.1 hl).2.1.subset (huV hx)
      have hxW := (mem_childClusters.1 hW₁).2.1.subset (hu hx)
      have hyW := (mem_childClusters.1 hW₂).2.1.subset (hv hy)
      rcases hH.subset_or_subset_of_mem hV hW hxV hxW with h | h
      · rcases h.eq_or_ssubset with rfl | h
        · exact same hl hW₁ (huV hx) (hu hx)
        · -- `V` is strictly below `W`, so below one child of `W`, which holds `x` and `y`
          obtain ⟨D, hD, hVD⟩ := hH.exists_mem_childClusters_superset hV h
          exact absurd ((same hD hW₁ (hVD hxV) (hu hx)).symm.trans
            (same hD hW₂ (hVD (hvV' hy)) (hv hy))) hne
      · rcases h.eq_or_ssubset with rfl | h
        · exact same hl hW₁ (huV hx) (hu hx)
        · -- `W` is strictly below `V`, so below the child of `V` that holds `x`: the left child
          obtain ⟨D, hD, hWD⟩ := hH.exists_mem_childClusters_superset hW h
          have hDl : D = G.left V := same hD hl (hWD hxW) (huV hx)
          exact ((mem_sdiff.1 (hvV hy)).2 (hDl ▸ hWD hyW)).elim
  · intro hl
    refine Or.inr ⟨W, hW, quartets_two_le_card hG hW₁, hl ▸ hu, fun z hz => ?_⟩
    simp only [GeneTree.right, mem_sdiff, hl]
    exact ⟨(mem_childClusters.1 hW₂).2.1.subset (hv hz), disjoint_right.1 hdisj (hv hz)⟩

omit [Fintype X] in
/-- **Lemma 1** (`lemma1`). If `Q₁ ≡ Q₂` and `Q₁ →^w P` then `Q₂ →^w P`.

The proof checks the three conditions of Definition 7 for `Q₂`, as the supplement's points (i) to
(iii) do. The supplement's first sentence, that `P` can anchor `Q₁` only if every species tree with
the node `P` matches `Ω(G|Q₁)`, is false as written and is not used (E9 in the report). -/
theorem lemma1 (hG : G.IsTagged) {Q₁ Q₂ w : Finset (Fin G.m)} {P : Finset (Finset X)}
    (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) (h₁ : G.MapsLeft w P Q₁) : G.MapsLeft w P Q₂ := by
  obtain ⟨hs₁, hw, hcan, u, hu, hfirst, B, hB, hsub⟩ := h₁
  -- `Q₂` is an SQ with the anchor LCA `w`, on the species of `Q₁`, which `P` can anchor
  refine ⟨h₂, h.2.symm.trans hw, h.1 ▸ hcan, ?_⟩
  -- by the proof of Proposition 1, the genes of `Q₂` are placed as those of `Q₁`
  obtain ⟨W, W₁, W₂, a, b, c, d, rfl, hW, hW₁, hW₂, hne, hab, ha, hb, hc, hd⟩ :=
    quartets_exists_config hG hs₁.1
  obtain ⟨a', b', c', d', rfl, la, lb, lc, ld, hab', ha', hb', hc', hd'⟩ :=
    quartets_equivalent hG hs₁ h₂ h hW hW₁ hW₂ hne hab ha hb hc hd
  have hW₁W := (mem_childClusters.1 hW₁).2.1
  have hdisj := hG.binary.1.disjoint_of_mem_childClusters hW₁ hW₂ hne
  rcases hd' with ⟨hd, hd'⟩ | ⟨hcd, hd, hcd', hd'⟩
  · -- unbalanced: the first anchor is the least common ancestor of the cherry `a, b`
    obtain ⟨-, hP, hPQ, -, hanch, -⟩ := quartets_unbalanced hG hW hW₁ hW₂ hne hab ha hb hc hd
    obtain ⟨-, hP', hPQ', -, hanch', -⟩ :=
      quartets_unbalanced hG hW hW₁ hW₂ hne hab' ha' hb' hc' hd'
    rw [hanch, mem_insert, mem_singleton] at hu
    rcases hu with hu | hu
    · subst hu
      refine ⟨G.lcaOf {a', b'}, by rw [hanch']; simp, fun v hv hvne => ?_, B, hB, ?_⟩
      · rw [hanch', mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · exact absurd hv hvne
        · rw [hv]
          exact Or.inl (hP'.trans_ssubset hW₁W)
      · rw [inter_comm, hPQ']
        rw [inter_comm, hPQ] at hsub
        simpa [species, image_insert, la, lb] using hsub
    · exfalso
      rw [hu] at hfirst
      have hne' : G.lcaOf {a, b} ≠ W := fun e => not_subset_of_ssubset hW₁W (e ▸ hP)
      exact quartets_not_postBefore_of_subset ⟨a, subset_lca _ _ (by simp)⟩
        (hP.trans hW₁W.subset) (hfirst _ (by rw [hanch]; simp) hne')
  · -- balanced: the first anchor is the cherry below the left child of `w`
    obtain ⟨-, hP₁, hP₂, hP₁Q, hP₂Q, -, hanch, -⟩ :=
      quartets_balanced hG hW hW₁ hW₂ hne hab ha hb hcd hc hd
    obtain ⟨-, hP₁', hP₂', hP₁Q', hP₂Q', -, hanch', -⟩ :=
      quartets_balanced hG hW hW₁ hW₂ hne hab' ha' hb' hcd' hc' hd'
    have hne₁₂ : G.lcaOf {c, d} ≠ G.lcaOf {a, b} := fun e =>
      disjoint_left.1 hdisj (hP₁ (e ▸ subset_lca _ _ (by simp) : c ∈ G.lcaOf {a, b})) hc
    rw [hanch, mem_insert, mem_singleton] at hu
    rcases hu with hu | hu <;> subst hu
    · have hl : G.left W = W₁ :=
        (quartets_postBefore_iff hG hW hW₁ hW₂ hne hP₁ hP₂ ⟨a, subset_lca _ _ (by simp)⟩
          ⟨c, subset_lca _ _ (by simp)⟩).1 (hfirst _ (by rw [hanch]; simp) hne₁₂)
      refine ⟨G.lcaOf {a', b'}, by rw [hanch']; simp, fun v hv hvne => ?_, B, hB, ?_⟩
      · rw [hanch', mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · exact absurd hv hvne
        · rw [hv]
          exact (quartets_postBefore_iff hG hW hW₁ hW₂ hne hP₁' hP₂'
            ⟨a', subset_lca _ _ (by simp)⟩ ⟨c', subset_lca _ _ (by simp)⟩).2 hl
      · rw [inter_comm, hP₁Q']
        rw [inter_comm, hP₁Q] at hsub
        simpa [species, image_insert, la, lb] using hsub
    · have hl : G.left W = W₂ :=
        (quartets_postBefore_iff hG hW hW₂ hW₁ hne.symm hP₂ hP₁ ⟨c, subset_lca _ _ (by simp)⟩
          ⟨a, subset_lca _ _ (by simp)⟩).1 (hfirst _ (by rw [hanch]; simp) hne₁₂.symm)
      refine ⟨G.lcaOf {c', d'}, by rw [hanch']; simp, fun v hv hvne => ?_, B, hB, ?_⟩
      · rw [hanch', mem_insert, mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]
          exact (quartets_postBefore_iff hG hW hW₂ hW₁ hne.symm hP₂' hP₁'
            ⟨c', subset_lca _ _ (by simp)⟩ ⟨a', subset_lca _ _ (by simp)⟩).2 hl
        · exact absurd hv hvne
      · rw [inter_comm, hP₂Q']
        rw [inter_comm, hP₂Q] at hsub
        simpa [species, image_insert, lc, ld] using hsub

omit [Fintype X] in
/-- **The note after Definition 5** (`def5:missing`). A gene tree with no gene in the species `x`
contributes no quartet with `x`: every equivalence class that its score counts avoids `x`. -/
theorem not_mem_of_mem_classes (T : Finset (Finset X)) {x : X} (hx : ∀ g, G.label g ≠ x)
    {p : Finset X × Finset (Fin G.m)}
    (hp : p ∈ (G.sqs.filter (G.Matches T)).image fun Q => (G.species Q, G.anchorLCA Q)) :
    x ∉ p.1 := by
  obtain ⟨Q, -, rfl⟩ := mem_image.1 hp
  intro hxQ
  obtain ⟨g, -, hg⟩ := mem_image.1 (show x ∈ G.species Q from hxQ)
  exact hx g hg

end GeneTree

end AstralPro
