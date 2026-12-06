module

public import AstralPro.Score.Lemma2
public import Astral.Approach.Tripartitions
public import AstralPro.External.Mirarab2014.Lemma1

/-!
# Lemmas 3 and 4: the weights `w_pro` add up to the per-locus quartet score

Zhang et al. 2020, "Weight Calculation". Lemma 3 says that a matching SQ is mapped from left to
exactly one node of the species tree; Lemma 4 sums the counts of Lemma 2 over the nodes of the gene
trees and of the species tree: `q(S, 𝒢) = Σ_{P ∈ P(S)} w_pro(P)`.

## The first anchor

Condition 2 of Definition 7 looks at the anchor of `Q` that comes first in a postorder traversal of
`G`. The two anchors of a quartet are nested or disjoint; the first is the inner one, or the one in
the left subtree of their least common ancestor, and the genes of `Q` below it are a cherry
`{a, b}` of the topology `ab|cd` of `Q` on `G`. The sides of the splits of `Ω(G|Q)` on species are
then the sets of one or three species of `α_G(Q)` and the two cherries `α_G({a, b})`,
`α_G({c, d})`.
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

variable {G : GeneTree X}

/-! ### Children, anchors and the postorder -/

omit [Fintype X] [DecidableEq X] in
private theorem isAnchor_of_mem {Q U : Finset (Fin G.m)} (h : U ∈ G.anchors Q) :
    G.IsAnchor Q U :=
  (mem_filter.1 h).2

omit [Fintype X] in
/-- The left child of an internal node is below it. -/
private theorem left_subset (hG : G.IsTagged) {W : Finset (Fin G.m)} (hW : W ∈ G.clusters)
    (h2 : 2 ≤ #W) : G.left W ⊆ W :=
  (mem_childClusters.1 (hG.left_mem W hW h2)).2.1.subset

omit [Fintype X] in
/-- A child of an internal node other than its left child is below its right child. -/
private theorem subset_right (hG : G.IsTagged) {W C : Finset (Fin G.m)} (hW : W ∈ G.clusters)
    (h2 : 2 ≤ #W) (hC : C ∈ childClusters G.clusters W) (hne : C ≠ G.left W) :
    C ⊆ G.right W := by
  have hd := hG.binary.1.disjoint_of_mem_childClusters hC (hG.left_mem W hW h2) hne
  intro y hy
  exact mem_sdiff.2 ⟨(mem_childClusters.1 hC).2.1.subset hy, disjoint_left.1 hd hy⟩

omit [Fintype X] [DecidableEq X] in
/-- A node does not come before a nonempty node below it. -/
private theorem not_postBefore_of_ssubset {U V : Finset (Fin G.m)} (hV : V.Nonempty)
    (h : V ⊂ U) : ¬ G.PostBefore U V := by
  rintro (h' | ⟨W, -, hUW, hVW⟩)
  · exact ssubset_asymm h h'
  · obtain ⟨y, hy⟩ := hV
    exact (mem_sdiff.1 (hVW hy)).2 (hUW (h.subset hy))

omit [Fintype X] in
/-- Two nonempty nodes cannot lie in the left and right subtrees of `W` and in the right and left
subtrees of a node `W' ⊇ W`. -/
private theorem postBefore_core (hG : G.IsTagged) {U V W W' : Finset (Fin G.m)}
    (hU : U.Nonempty) (hV : V.Nonempty) (hW : W ∈ G.clusters) (hW' : W' ∈ G.clusters)
    (h2W : 2 ≤ #W) (h1 : U ⊆ G.left W) (h2 : V ⊆ G.right W) (h3 : V ⊆ G.left W')
    (h4 : U ⊆ G.right W') (hWW' : W ⊆ W') : False := by
  obtain ⟨y, hy⟩ := hU
  rcases LE.le.eq_or_ssubset hWW' with rfl | hlt
  · exact (mem_sdiff.1 (h4 hy)).2 (h1 hy)
  · obtain ⟨C, hC, hWC⟩ := hG.binary.1.exists_mem_childClusters_superset hW hlt
    have h2W' : 2 ≤ #W' := h2W.trans (card_lt_card hlt).le
    by_cases hCl : C = G.left W'
    · exact (mem_sdiff.1 (h4 hy)).2 (hCl ▸ hWC (left_subset hG hW h2W (h1 hy)))
    · obtain ⟨z, hz⟩ := hV
      have := subset_right hG hW' h2W' hC hCl (hWC (mem_sdiff.1 (h2 hz)).1)
      exact (mem_sdiff.1 this).2 (h3 hz)

omit [Fintype X] in
/-- The postorder is asymmetric on internal nodes. -/
private theorem postBefore_asymm (hG : G.IsTagged) {U V : Finset (Fin G.m)} (hU : 2 ≤ #U)
    (hV : 2 ≤ #V) (h₁ : G.PostBefore U V) (h₂ : G.PostBefore V U) : False := by
  have hUn : U.Nonempty := card_pos.1 (by omega)
  have hVn : V.Nonempty := card_pos.1 (by omega)
  rcases h₁ with h₁ | ⟨W, hW, h1, h2⟩
  · exact not_postBefore_of_ssubset hUn h₁ h₂
  rcases h₂ with h₂ | ⟨W', hW', h3, h4⟩
  · exact not_postBefore_of_ssubset hVn h₂ (Or.inr ⟨W, hW, h1, h2⟩)
  have hVW : V ⊆ W := fun y hy => (mem_sdiff.1 (h2 hy)).1
  have hUW' : U ⊆ W' := fun y hy => (mem_sdiff.1 (h4 hy)).1
  have h2W : 2 ≤ #W := hV.trans (card_le_card hVW)
  have h2W' : 2 ≤ #W' := hU.trans (card_le_card hUW')
  have hVW' : V ⊆ W' := h3.trans (left_subset hG hW' h2W')
  obtain ⟨y, hy⟩ := hVn
  rcases hG.binary.1.subset_or_subset_of_mem hW hW' (hVW hy) (hVW' hy) with h | h
  · exact postBefore_core hG hUn ⟨y, hy⟩ hW hW' h2W h1 h2 h3 h4 h
  · exact postBefore_core hG ⟨y, hy⟩ hUn hW' hW h2W' h3 h4 h1 h2 h

omit [Fintype X] in
/-- An anchor has the genes of `Q` in at least two of its children. -/
private theorem two_le_card_inter (hG : G.IsTagged) {Q U : Finset (Fin G.m)}
    (hU : G.IsAnchor Q U) : 2 ≤ #(Q ∩ U) := by
  obtain ⟨-, h2, hch, -⟩ := hU
  obtain ⟨C₁, h₁, C₂, h₂, hne⟩ := one_lt_card.1 (hG.binary.1.two_le_card_childClusters h2)
  obtain ⟨a, ha⟩ := hch C₁ h₁
  obtain ⟨b, hb⟩ := hch C₂ h₂
  have hd := hG.binary.1.disjoint_of_mem_childClusters h₁ h₂ hne
  refine one_lt_card.2 ⟨a, mem_inter.2 ⟨(mem_inter.1 ha).2,
    (mem_childClusters.1 h₁).2.1.subset (mem_inter.1 ha).1⟩, b, mem_inter.2 ⟨(mem_inter.1 hb).2,
    (mem_childClusters.1 h₂).2.1.subset (mem_inter.1 hb).1⟩, fun hab => ?_⟩
  subst hab
  exact disjoint_left.1 hd (mem_inter.1 ha).1 (mem_inter.1 hb).1

omit [Fintype X] in
/-- An anchor of `Q` is the least common ancestor of the genes of `Q` below it. -/
private theorem lca_inter_anchor (hG : G.IsTagged) {Q U : Finset (Fin G.m)}
    (hU : G.IsAnchor Q U) : lca G.clusters (Q ∩ U) = U := by
  have hH := hG.binary.1
  have hne : (Q ∩ U).Nonempty := card_pos.1 (by have := two_le_card_inter hG hU; omega)
  obtain ⟨hUc, h2, hch, -⟩ := hU
  have hsub : lca G.clusters (Q ∩ U) ⊆ U := lca_subset hUc inter_subset_right
  by_contra hneq
  obtain ⟨C, hC, hLC⟩ := hH.exists_mem_childClusters_superset (hH.lca_mem hne)
    (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩)
  obtain ⟨D, hD, hDC⟩ := exists_mem_ne (hH.two_le_card_childClusters h2) C
  obtain ⟨y, hy⟩ := hch D hD
  have hyC : y ∈ C := hLC (subset_lca _ _ (mem_inter.2 ⟨(mem_inter.1 hy).2,
    (mem_childClusters.1 hD).2.1.subset (mem_inter.1 hy).1⟩))
  exact disjoint_left.1 (hH.disjoint_of_mem_childClusters hD hC hDC) (mem_inter.1 hy).1 hyC

/-- The two anchors of a quartet are ordered by the postorder: one of them comes first. -/
private theorem exists_first (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    ∃ u ∈ G.anchors Q, ∀ v ∈ G.anchors Q, v ≠ u → G.PostBefore u v := by
  have hH := hG.binary.1
  obtain ⟨a₁, a₂, hne, heq⟩ := card_eq_two.1 (card_anchors hG hQ)
  have hm₁ : a₁ ∈ G.anchors Q := by rw [heq]; exact mem_insert_self _ _
  have hm₂ : a₂ ∈ G.anchors Q := by rw [heq]; exact mem_insert_of_mem (mem_singleton_self _)
  have h₁ := isAnchor_of_mem hm₁
  have h₂ := isAnchor_of_mem hm₂
  suffices h : G.PostBefore a₁ a₂ ∨ G.PostBefore a₂ a₁ by
    rcases h with h | h
    · refine ⟨a₁, hm₁, fun v hv hva => ?_⟩
      rw [heq, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd rfl hva
      · exact h
    · refine ⟨a₂, hm₂, fun v hv hva => ?_⟩
      rw [heq, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact h
      · exact absurd rfl hva
  by_cases hd : Disjoint a₁ a₂
  · have hn₁ : a₁.Nonempty := card_pos.1 (by have := h₁.2.1; omega)
    have hn₂ : a₂.Nonempty := card_pos.1 (by have := h₂.2.1; omega)
    set W := lca G.clusters (a₁ ∪ a₂) with hWdef
    have hW : W ∈ G.clusters := hH.lca_mem (hn₁.mono subset_union_left)
    have h1W : a₁ ⊆ W := subset_union_left.trans (subset_lca _ _)
    have h2W : a₂ ⊆ W := subset_union_right.trans (subset_lca _ _)
    have hlt₁ : a₁ ⊂ W := Finset.ssubset_iff_subset_ne.2 ⟨h1W, fun h => by
      obtain ⟨y, hy⟩ := hn₂
      exact disjoint_left.1 hd (h ▸ h2W hy) hy⟩
    have hlt₂ : a₂ ⊂ W := Finset.ssubset_iff_subset_ne.2 ⟨h2W, fun h => by
      obtain ⟨y, hy⟩ := hn₁
      exact disjoint_left.1 hd hy (h ▸ h1W hy)⟩
    obtain ⟨C₁, hC₁, h1C⟩ := hH.exists_mem_childClusters_superset h₁.1 hlt₁
    obtain ⟨C₂, hC₂, h2C⟩ := hH.exists_mem_childClusters_superset h₂.1 hlt₂
    have hC₁₂ : C₁ ≠ C₂ := by
      rintro rfl
      have hsub : W ⊆ C₁ := lca_subset (mem_childClusters.1 hC₁).1 (union_subset h1C h2C)
      exact (mem_childClusters.1 hC₁).2.1.2 hsub
    have h2 : 2 ≤ #W := h₁.2.1.trans (card_le_card h1W)
    have hl := hG.left_mem W hW h2
    have hcard := (isBinaryHierarchy_iff_card_childClusters.1 hG.binary).2 W hW h2
    have hleft : G.left W = C₁ ∨ G.left W = C₂ := by
      by_contra hcon
      simp only [not_or] at hcon
      have h3 : #({C₁, C₂, G.left W} : Finset (Finset (Fin G.m))) = 3 :=
        card_eq_three.2 ⟨C₁, C₂, G.left W, hC₁₂, Ne.symm hcon.1, Ne.symm hcon.2, rfl⟩
      have hsub : ({C₁, C₂, G.left W} : Finset (Finset (Fin G.m))) ⊆
          childClusters G.clusters W := by
        intro E hE
        simp only [mem_insert, mem_singleton] at hE
        rcases hE with rfl | rfl | rfl <;> assumption
      have := card_le_card hsub
      omega
    rcases hleft with hl₁ | hl₂
    · refine Or.inl (Or.inr ⟨W, hW, by rw [hl₁]; exact h1C, h2C.trans ?_⟩)
      exact subset_right hG hW h2 hC₂ fun h => hC₁₂ (hl₁.symm.trans h.symm)
    · refine Or.inr (Or.inr ⟨W, hW, by rw [hl₂]; exact h2C, h1C.trans ?_⟩)
      exact subset_right hG hW h2 hC₁ fun h => hC₁₂ (h.trans hl₂)
  · rcases hH.subset_or_subset_of_not_disjoint h₁.1 h₂.1 hd with h | h
    · exact Or.inl (Or.inl (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩))
    · exact Or.inr (Or.inl (Finset.ssubset_iff_subset_ne.2 ⟨h, hne.symm⟩))

omit [Fintype X] in
/-- The anchor that comes first in the postorder is unique. -/
private theorem first_unique (hG : G.IsTagged) {Q u u' : Finset (Fin G.m)}
    (hu : u ∈ G.anchors Q) (hfu : ∀ v ∈ G.anchors Q, v ≠ u → G.PostBefore u v)
    (hu' : u' ∈ G.anchors Q) (hfu' : ∀ v ∈ G.anchors Q, v ≠ u' → G.PostBefore u' v) :
    u = u' := by
  by_contra h
  exact postBefore_asymm hG (isAnchor_of_mem hu).2.1 (isAnchor_of_mem hu').2.1
    (hfu u' hu' (Ne.symm h)) (hfu' u hu h)

/-- The genes of `Q` below the anchor that comes first in the postorder are a cherry `{a, b}` of the
topology of `Q`: two genes. -/
private theorem card_inter_first (hG : G.IsTagged) {Q u : Finset (Fin G.m)} (hQ : #Q = 4)
    (hu : u ∈ G.anchors Q) (hfu : ∀ v ∈ G.anchors Q, v ≠ u → G.PostBefore u v) :
    #(Q ∩ u) = 2 := by
  have hH := hG.binary.1
  have hua := isAnchor_of_mem hu
  obtain ⟨v, hv, hvu⟩ := exists_mem_ne (by rw [card_anchors hG hQ]; norm_num) u
  have hva := isAnchor_of_mem hv
  have hpb := hfu v hv hvu
  have h2u := two_le_card_inter hG hua
  have h2v := two_le_card_inter hG hva
  refine le_antisymm ?_ h2u
  by_cases hd : Disjoint u v
  · have h4 : #(Q ∩ u) + #(Q ∩ v) ≤ 4 := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right hd))]
      exact hQ ▸ card_le_card (union_subset inter_subset_left inter_subset_left)
    omega
  · rcases hH.subset_or_subset_of_not_disjoint hua.1 hva.1 hd with h | h
    · have hlt : u ⊂ v := Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hvu⟩
      obtain ⟨C, hC, huC⟩ := hH.exists_mem_childClusters_superset hua.1 hlt
      obtain ⟨D, hD, hDC⟩ := exists_mem_ne (hH.two_le_card_childClusters hva.2.1) C
      obtain ⟨y, hy⟩ := hva.2.2.1 D hD
      have hyu : y ∉ Q ∩ u := fun h' => disjoint_left.1
        (hH.disjoint_of_mem_childClusters hD hC hDC) (mem_inter.1 hy).1 (huC (mem_inter.1 h').2)
      have hsub : insert y (Q ∩ u) ⊆ Q ∩ v :=
        insert_subset (mem_inter.2 ⟨(mem_inter.1 hy).2,
          (mem_childClusters.1 hD).2.1.subset (mem_inter.1 hy).1⟩) (inter_subset_inter_left h)
      have h3 : #(Q ∩ v) < 4 := hQ ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨inter_subset_left, fun he => hva.2.2.2 (by rw [← he]; exact inter_subset_right)⟩)
      have := card_le_card hsub
      rw [card_insert_of_notMem hyu] at this
      omega
    · exact absurd hpb (not_postBefore_of_ssubset (card_pos.1 (by have := hva.2.1; omega))
        (Finset.ssubset_iff_subset_ne.2 ⟨h, hvu⟩))

/-! ### The species of an SQ -/

omit [Fintype X] in
/-- The genes of an SQ are in four different species: `α_G` is injective on them. -/
private theorem injOn_label {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) : Set.InjOn G.label Q :=
  card_image_iff.1 (hQ.2.1.trans hQ.1.symm)

omit [Fintype X] in
private theorem card_species {Q A : Finset (Fin G.m)} (hQ : G.IsSQ Q) (hA : A ⊆ Q) :
    #(G.species A) = #A :=
  card_image_of_injOn ((injOn_label hQ).mono (coe_subset.2 hA))

omit [Fintype X] in
private theorem species_sdiff {Q A : Finset (Fin G.m)} (hQ : G.IsSQ Q) (hA : A ⊆ Q) :
    G.species (Q \ A) = G.species Q \ G.species A :=
  image_sdiff_of_injOn (injOn_label hQ) hA

omit [Fintype X] in
private theorem species_singleton (q : Fin G.m) : G.species {q} = {G.label q} :=
  image_singleton _ _

omit [Fintype X] in
/-- A proper nonempty subset of four elements has one, two or three elements. -/
private theorem cases_of_subset {s A : Finset X} (hs : #s = 4) (hA : A ⊆ s) (hn : A.Nonempty)
    (hn' : (s \ A).Nonempty) :
    (∃ y ∈ s, A = {y}) ∨ #A = 2 ∨ (∃ y ∈ s, A = s \ {y}) := by
  have h1 := card_pos.2 hn
  have h2 := card_pos.2 hn'
  have hsum := card_sdiff_add_card_eq_card hA
  rcases (by omega : #A = 1 ∨ #A = 2 ∨ #A = 3) with h | h | h
  · obtain ⟨y, rfl⟩ := card_eq_one.1 h
    exact Or.inl ⟨y, hA (mem_singleton_self y), rfl⟩
  · exact Or.inr (Or.inl h)
  · obtain ⟨y, hy⟩ := card_eq_one.1 (by omega : #(s \ A) = 1)
    refine Or.inr (Or.inr ⟨y, (mem_sdiff.1 (hy ▸ mem_singleton_self y)).1, ?_⟩)
    rw [← hy, Finset.sdiff_sdiff_eq_self hA]

omit [Fintype X] in
/-- A cluster with two genes of `Q` holds the cherry `Q ∩ u` or the other cherry `Q \ u`. -/
private theorem inter_eq_of_card (hG : G.IsTagged) {Q u C : Finset (Fin G.m)} (hQ : #Q = 4)
    (hu : u ∈ G.clusters) (hcard : #(Q ∩ u) = 2) (hC : C ∈ G.clusters) (hC2 : #(C ∩ Q) = 2) :
    C ∩ Q = Q ∩ u ∨ C ∩ Q = Q \ u := by
  have hsd : #(Q \ u) = 2 := by have := card_sdiff_add_card_inter Q u; omega
  by_cases hd : Disjoint C u
  · exact Or.inr (eq_of_subset_of_card_le (fun y hy => mem_sdiff.2 ⟨(mem_inter.1 hy).2,
      disjoint_left.1 hd (mem_inter.1 hy).1⟩) (by omega))
  · rcases hG.binary.1.subset_or_subset_of_not_disjoint hC hu hd with h | h
    · exact Or.inl (eq_of_subset_of_card_le (fun y hy => mem_inter.2 ⟨(mem_inter.1 hy).2,
        h (mem_inter.1 hy).1⟩) (by omega))
    · exact Or.inl (eq_of_subset_of_card_le (fun y hy => mem_inter.2 ⟨h (mem_inter.1 hy).2,
        (mem_inter.1 hy).1⟩) (by omega)).symm

omit [Fintype X] in
private theorem mem_geneSides_left {Q C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hn : (C ∩ Q).Nonempty) (hQC : ¬ Q ⊆ C) : G.species (C ∩ Q) ∈ G.geneSides Q :=
  mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hC, hn, hQC⟩))

omit [Fintype X] in
private theorem mem_geneSides_right {Q C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hn : (C ∩ Q).Nonempty) (hQC : ¬ Q ⊆ C) : G.species (Q \ C) ∈ G.geneSides Q :=
  mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hC, hn, hQC⟩))

omit [Fintype X] in
/-- The sides of the splits of `Ω(G|Q)`, for an SQ `Q` with the cherry `Q ∩ u`: the sets of one or
three of its species, and the species of the two cherries. -/
private theorem mem_geneSides_iff (hG : G.IsTagged) {Q u : Finset (Fin G.m)} (hQ : G.IsSQ Q)
    (hu : u ∈ G.clusters) (hcard : #(Q ∩ u) = 2) {A : Finset X} :
    A ∈ G.geneSides Q ↔ A ⊆ G.species Q ∧ A.Nonempty ∧ (G.species Q \ A).Nonempty ∧
      (#A = 2 → A = G.species (Q ∩ u) ∨ A = G.species Q \ G.species (Q ∩ u)) := by
  have hH := hG.binary.1
  have hsx : G.species Q \ G.species (Q ∩ u) = G.species (Q \ u) := by
    rw [← species_sdiff hQ inter_subset_left, sdiff_inter_self_left]
  have hQ4 := hQ.1
  rw [hsx]
  constructor
  · intro hA
    simp only [geneSides, mem_union, mem_image, mem_filter] at hA
    rcases hA with ⟨C, ⟨hC, hCn, hQC⟩, rfl⟩ | ⟨C, ⟨hC, hCn, hQC⟩, rfl⟩
    · refine ⟨image_subset_image inter_subset_right, hCn.image _, ?_, fun h2 => ?_⟩
      · rw [← species_sdiff hQ inter_subset_right, sdiff_inter_self_right]
        exact (sdiff_nonempty.2 hQC).image _
      · rw [card_species hQ inter_subset_right] at h2
        rcases inter_eq_of_card hG hQ4 hu hcard hC h2 with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr rfl
    · refine ⟨image_subset_image sdiff_subset, (sdiff_nonempty.2 hQC).image _, ?_, fun h2 => ?_⟩
      · rw [← species_sdiff hQ sdiff_subset]
        obtain ⟨y, hy⟩ := hCn
        exact ⟨G.label y, mem_image_of_mem _ (mem_sdiff.2 ⟨(mem_inter.1 hy).2,
          fun h => (mem_sdiff.1 h).2 (mem_inter.1 hy).1⟩)⟩
      · rw [card_species hQ sdiff_subset] at h2
        have h2' : #(C ∩ Q) = 2 := by
          have := card_sdiff_add_card_inter Q C
          rw [inter_comm] at this
          omega
        have hQC' : Q \ C = Q \ (C ∩ Q) := (sdiff_inter_self_right Q C).symm
        rcases inter_eq_of_card hG hQ4 hu hcard hC h2' with h | h <;> rw [hQC', h]
        · rw [sdiff_inter_self_left]
          exact Or.inr rfl
        · rw [← sdiff_inter_self_left Q u, Finset.sdiff_sdiff_eq_self inter_subset_left]
          exact Or.inl rfl
  · rintro ⟨hAs, hn, hn', h2⟩
    have hQu : ¬ Q ⊆ u := fun h => by
      rw [inter_eq_left.2 h] at hcard
      omega
    have hun : (u ∩ Q).Nonempty := card_pos.1 (by rw [inter_comm]; omega)
    have hQq : ∀ q ∈ Q, ¬ Q ⊆ {q} := fun q _ h => by
      have := card_le_card h
      rw [card_singleton] at this
      omega
    rcases cases_of_subset hQ.2.1 hAs hn hn' with ⟨y, hy, rfl⟩ | h | ⟨y, hy, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      have hqn : ({q} ∩ Q).Nonempty := by
        rw [singleton_inter_of_mem hq]
        exact singleton_nonempty q
      have := mem_geneSides_left (hH.2.1 q) hqn (hQq q hq)
      rwa [singleton_inter_of_mem hq, species_singleton] at this
    · rcases h2 h with rfl | rfl
      · have := mem_geneSides_left hu hun hQu
        rwa [inter_comm] at this
      · exact mem_geneSides_right hu hun hQu
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      have hqn : ({q} ∩ Q).Nonempty := by
        rw [singleton_inter_of_mem hq]
        exact singleton_nonempty q
      have := mem_geneSides_right (hH.2.1 q) hqn (hQq q hq)
      rwa [species_sdiff hQ (singleton_subset_iff.2 hq), species_singleton] at this

omit [Fintype X] in
private theorem mem_speciesSides {T : Finset (Finset X)} {s A : Finset X} (hA : A ∈ T)
    (hn : (A ∩ s).Nonempty) (hn' : (s \ A).Nonempty) : A ∩ s ∈ speciesSides T s :=
  mem_image_of_mem _ (mem_filter.2 ⟨hA, hn, hn'⟩)

/-- The sides of the splits of `S|s` for four species `s`, when a side `B` of `S` cuts out the two
species `x` of `s`: the sets of one or three species of `s`, `x` and `s \ x`. -/
private theorem mem_speciesSides_iff {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {s x B : Finset X} (hs : #s = 4) (hB : B ∈ T) (hBx : B ∩ s = x) (hx : #x = 2)
    {A : Finset X} :
    A ∈ speciesSides T s ↔ A ⊆ s ∧ A.Nonempty ∧ (s \ A).Nonempty ∧
      (#A = 2 → A = x ∨ A = s \ x) := by
  have hU := hT.isUnrootedTree
  have hxs : x ⊆ s := hBx ▸ inter_subset_right
  have hsx : #(s \ x) = 2 := by rw [card_sdiff_of_subset hxs, hs, hx]
  have hsB : s \ B = s \ x := by rw [← hBx, sdiff_inter_self_right]
  constructor
  · intro hA
    obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
    obtain ⟨hA'T, hn, hn'⟩ := mem_filter.1 hA'
    refine ⟨inter_subset_right, hn, by rwa [sdiff_inter_self_right], fun h2 => ?_⟩
    rcases hU.compatible hA'T hB with h | h | h | h
    · exact Or.inl (eq_of_subset_of_card_le (hBx ▸ inter_subset_inter_right h) (by omega))
    · exact Or.inl (eq_of_subset_of_card_le (hBx ▸ inter_subset_inter_right h) (by omega)).symm
    · refine Or.inr (eq_of_subset_of_card_le (fun y hy => ?_) (by omega))
      rw [← hsB]
      exact mem_sdiff.2 ⟨(mem_inter.1 hy).2, disjoint_left.1 h (mem_inter.1 hy).1⟩
    · refine Or.inr (eq_of_subset_of_card_le (fun y hy => ?_) (by omega)).symm
      rw [← hsB] at hy
      obtain ⟨hys, hyB⟩ := mem_sdiff.1 hy
      have : y ∈ A' ∪ B := h ▸ mem_univ y
      exact mem_inter.2 ⟨(mem_union.1 this).resolve_right hyB, hys⟩
  · rintro ⟨hAs, hn, hn', h2⟩
    have hX : 2 ≤ Fintype.card X := by
      have := card_le_univ s
      omega
    have hSF := hU.isSplitFamily hX
    rcases cases_of_subset hs hAs hn hn' with ⟨y, hy, rfl⟩ | h | ⟨y, hy, rfl⟩
    · have := mem_speciesSides (hSF.singleton_mem y)
        (by rw [singleton_inter_of_mem hy]; exact singleton_nonempty y) hn'
      rwa [singleton_inter_of_mem hy] at this
    · rcases h2 h with rfl | rfl
      · have := mem_speciesSides hB (by rw [hBx]; exact hn) (by rw [hsB]; exact hn')
        rwa [hBx] at this
      · have hBc : Bᶜ ∩ s = s \ B := by
          ext z
          simp only [mem_inter, mem_compl, mem_sdiff]
          tauto
        have hsBc : s \ Bᶜ = B ∩ s := by
          ext z
          simp only [mem_inter, mem_compl, mem_sdiff, not_not]
          tauto
        have := mem_speciesSides (hSF.compl_mem B hB) (by rw [hBc, hsB]; exact hn)
          (by rw [hsBc, hBx]; exact card_pos.1 (by omega))
        rwa [hBc, hsB] at this
    · have hyc : ({y} : Finset X)ᶜ ∩ s = s \ {y} := by
        ext z
        simp only [mem_inter, mem_compl, mem_sdiff]
        tauto
      have := mem_speciesSides (hSF.compl_mem _ (hSF.singleton_mem y)) (by rw [hyc]; exact hn)
        ⟨y, mem_sdiff.2 ⟨hy, fun h => mem_compl.1 h (mem_singleton_self y)⟩⟩
      rwa [hyc] at this

private theorem isVertexPartition_of_mem {T P : Finset (Finset X)} (hP : P ∈ Astral.vertices T) :
    IsVertexPartition T P := by
  classical
  exact (mem_filter.1 hP).2

/-- A node of a binary tree that can anchor four species `s`, with two of them, `x`, in its block
`B`: `B` holds no other species of `s`, and the two other species are in the two other blocks. -/
private theorem block_structure {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {P : Finset (Finset X)} (hP : P ∈ Astral.vertices T) {s x B : Finset X} (hs : #s = 4)
    (hc : CanAnchor P s) (hB : B ∈ P) (hxs : x ⊆ s) (hx : #x = 2) (hxB : x ⊆ B) :
    B ∩ s = x ∧ ∀ y₁ y₂, s \ x = {y₁, y₂} → Astral.Separates P y₁ y₂ x := by
  have hV : IsVertexPartition T P := isVertexPartition_of_mem hP
  have h3 := Astral.card_eq_three_of_mem_vertices hT hP
  obtain ⟨B₂, B₃, h23, he⟩ := card_eq_two.1 (by rw [card_erase_of_mem hB, h3] : #(P.erase B) = 2)
  have hB₂ : B₂ ∈ P.erase B := he ▸ mem_insert_self _ _
  have hB₃ : B₃ ∈ P.erase B := he ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hB₂B, hB₂P⟩ := mem_erase.1 hB₂
  obtain ⟨hB₃B, hB₃P⟩ := mem_erase.1 hB₃
  have d₁₂ := hV.pairwiseDisjoint B hB B₂ hB₂P (Ne.symm hB₂B)
  have d₁₃ := hV.pairwiseDisjoint B hB B₃ hB₃P (Ne.symm hB₃B)
  have d₂₃ := hV.pairwiseDisjoint B₂ hB₂P B₃ hB₃P h23
  obtain ⟨z₂, hz₂⟩ := hc B₂ hB₂P
  obtain ⟨z₃, hz₃⟩ := hc B₃ hB₃P
  have hsum : #(B ∩ s) + #(B₂ ∩ s) + #(B₃ ∩ s) ≤ #s := by
    rw [← card_union_of_disjoint (d₁₂.mono inter_subset_left inter_subset_left),
      ← card_union_of_disjoint (disjoint_union_left.2 ⟨d₁₃.mono inter_subset_left
        inter_subset_left, d₂₃.mono inter_subset_left inter_subset_left⟩)]
    exact card_le_card (union_subset (union_subset inter_subset_right inter_subset_right)
      inter_subset_right)
  have hBs : B ∩ s = x := (eq_of_subset_of_card_le (subset_inter hxB hxs) (by
    have := card_pos.2 ⟨z₂, hz₂⟩
    have := card_pos.2 ⟨z₃, hz₃⟩
    omega)).symm
  refine ⟨hBs, fun y₁ y₂ hy => ?_⟩
  have hz : ∀ {C : Finset X} {z : X}, Disjoint B C → z ∈ C ∩ s → z = y₁ ∨ z = y₂ :=
      fun {C z} hd hz => by
    have : z ∈ s \ x := mem_sdiff.2 ⟨(mem_inter.1 hz).2, fun h =>
      disjoint_left.1 hd (hxB h) (mem_inter.1 hz).1⟩
    rw [hy] at this
    simpa using this
  have hne : z₂ ≠ z₃ := fun h => disjoint_left.1 d₂₃ (mem_inter.1 hz₂).1 (h ▸ (mem_inter.1 hz₃).1)
  rcases hz d₁₂ hz₂ with rfl | rfl <;> rcases hz d₁₃ hz₃ with h | h
  · exact absurd h.symm hne
  · subst h
    exact ⟨B₂, hB₂P, B₃, hB₃P, B, hB, h23, hB₂B, hB₃B, (mem_inter.1 hz₂).1, (mem_inter.1 hz₃).1, hxB⟩
  · subst h
    exact ⟨B₃, hB₃P, B₂, hB₂P, B, hB, Ne.symm h23, hB₃B, hB₂B, (mem_inter.1 hz₃).1,
      (mem_inter.1 hz₂).1, hxB⟩
  · exact absurd h.symm hne

/-- **Lemma 3** (`lemma3`). An SQ `Q` whose topology matches the binary species tree `T` is mapped
from left, `Q →^{w_G(Q)} P`, to exactly one node `P` of `T`. -/
theorem lemma3 (hG : G.IsTagged) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) (hM : G.Matches T Q) :
    ∃! P, P ∈ Astral.vertices T ∧ G.MapsLeft (G.anchorLCA Q) P Q := by
  -- `Ω(G|Q) = ab|cd`, with `{a, b} = Q ∩ u` below the anchor `u` that comes first in postorder
  obtain ⟨u, hu, hfu⟩ := exists_first hG hQ.1
  have hua := isAnchor_of_mem hu
  have hcard := card_inter_first hG hQ.1 hu hfu
  set s := G.species Q with hs_def
  set x := G.species (Q ∩ u) with hx_def
  have hs4 : #s = 4 := hQ.2.1
  have hx2 : #x = 2 := (card_species hQ inter_subset_left).trans hcard
  have hxs : x ⊆ s := image_subset_image inter_subset_left
  have hsx2 : #(s \ x) = 2 := by rw [card_sdiff_of_subset hxs, hs4, hx2]
  have hne : x ≠ s \ x := fun h => by
    obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #x)
    have hz' := hz
    rw [h] at hz'
    exact (mem_sdiff.1 hz').2 hz
  -- the quartet tree `α(a)α(b)|α(c)α(d)` of `Ω(G|Q)`, induced by `T` since `Q` matches `T`
  have hxg : x ∈ G.geneSides Q := (mem_geneSides_iff hG hQ hua.1 hcard).2
    ⟨hxs, card_pos.1 (by omega), card_pos.1 (by omega : 0 < #(s \ x)), fun _ => Or.inl rfl⟩
  rw [show G.geneSides Q = speciesSides T s from hM] at hxg
  obtain ⟨A, hA, hAx⟩ := mem_image.1 hxg
  have hqt : IsQuartetTree ({x, s \ x} : Finset (Finset X)) := by
    refine ⟨card_pair hne, fun C hC => ?_, fun C hC D hD hCD => ?_⟩
    · simp only [mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    · simp only [mem_insert, mem_singleton] at hC hD
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact absurd rfl hCD
      · exact disjoint_sdiff
      · exact sdiff_disjoint
      · exact absurd rfl hCD
  set q : QuartetTree X := ⟨{x, s \ x}, hqt⟩ with hq_def
  have hqtaxa : q.taxa = s := by
    show ({x, s \ x} : Finset (Finset X)).sup id = s
    rw [sup_insert, sup_singleton]
    exact union_sdiff_of_subset hxs
  have hd : Displays T q :=
    ⟨A, (mem_filter.1 hA).1, by rw [hqtaxa, hAx]; exact mem_insert_self _ _⟩
  obtain ⟨x₁, x₂, -, hxe⟩ := card_eq_two.1 hx2
  obtain ⟨y₁, y₂, -, hye⟩ := card_eq_two.1 hsx2
  -- Mirarab et al. 2014: exactly two nodes `u'`, `v'` of `T` imply the quartet tree
  obtain ⟨u', -, v', hv', -, hiff, hsu, hsv⟩ := External.Mirarab2014.lemma1 hT hd
    (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (by rw [← hxe]; exact mem_insert_self _ _)
    (by rw [← hye]; exact mem_insert_of_mem (mem_singleton_self _))
    (by rw [← hxe, ← hye]; exact hne)
  have hys : ({y₁, y₂} : Finset X) ⊆ s := hye ▸ sdiff_subset
  refine ⟨v', ⟨hv', hQ, rfl, ?_, u, hu, hfu, ?_⟩, ?_⟩
  · -- `v'` has `α(c)`, `α(d)` in two parts and `α(a)`, `α(b)` in the third: it can anchor `Q`
    obtain ⟨A₁, hA₁, A₂, hA₂, D, hD, h12, h1D, h2D, hy₁, hy₂, hxD⟩ := hsv
    have heqv : ({A₁, A₂, D} : Finset (Finset X)) = v' := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro E hE
        simp only [mem_insert, mem_singleton] at hE
        rcases hE with rfl | rfl | rfl <;> assumption
      · rw [Astral.card_eq_three_of_mem_vertices hT hv',
          card_eq_three.2 ⟨A₁, A₂, D, h12, h1D, h2D, rfl⟩]
    intro E hE
    rw [← heqv] at hE
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl
    · exact ⟨y₁, mem_inter.2 ⟨hy₁, hys (by simp)⟩⟩
    · exact ⟨y₂, mem_inter.2 ⟨hy₂, hys (by simp)⟩⟩
    · exact ⟨x₁, mem_inter.2 ⟨hxD (by simp), hxs (by rw [hxe]; simp)⟩⟩
  · -- the genes `a`, `b` below the first anchor have their species in the third part of `v'`
    obtain ⟨-, -, -, -, D, hD, -, -, -, -, -, hxD⟩ := hsv
    exact ⟨D, hD, by rw [← hx_def, hxe]; exact hxD⟩
  · -- a node with `α(a)`, `α(b)` in one part is `v'`, not `u'`, which separates them
    rintro P ⟨hP, -, -, hcP, u'', hu'', hfu'', B, hB, hxB⟩
    obtain rfl := first_unique hG hu'' hfu'' hu hfu
    obtain ⟨-, hsep⟩ := block_structure hT hP hs4 hcP hB hxs hx2 hxB
    have hanc : Astral.IsAnchoredAtVertex P q := by
      refine Astral.Separates.isAnchoredAtVertex (a := y₁) (b := y₂) ?_ ?_
      · rw [hqtaxa, ← hye, Finset.sdiff_sdiff_eq_self hxs]
        exact hsep y₁ y₂ hye
      · rw [← hye]
        exact mem_insert_of_mem (mem_singleton_self _)
    rcases (hiff P hP).1 hanc with rfl | rfl
    · exfalso
      obtain ⟨A₁, hA₁, A₂, hA₂, -, -, h12, -, -, hx₁, hx₂, -⟩ := hsu
      have hV := isVertexPartition_of_mem hP
      have hxB' : ({x₁, x₂} : Finset X) ⊆ B := hxe ▸ hxB
      have e₁ : A₁ = B := by
        by_contra h
        exact disjoint_left.1 (hV.pairwiseDisjoint A₁ hA₁ B hB h) hx₁ (hxB' (by simp))
      have e₂ : A₂ = B := by
        by_contra h
        exact disjoint_left.1 (hV.pairwiseDisjoint A₂ hA₂ B hB h) hx₂ (hxB' (by simp))
      exact h12 (e₁.trans e₂.symm)
    · rfl

/-- An SQ mapped from left to a node of a binary species tree matches it. -/
theorem matches_of_mapsLeft (hG : G.IsTagged) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {Q w : Finset (Fin G.m)} {P : Finset (Finset X)} (hP : P ∈ Astral.vertices T)
    (h : G.MapsLeft w P Q) : G.Matches T Q := by
  obtain ⟨hQ, -, hc, u, hu, hfu, B, hB, hxB⟩ := h
  have hcard := card_inter_first hG hQ.1 hu hfu
  have hx2 : #(G.species (Q ∩ u)) = 2 := (card_species hQ inter_subset_left).trans hcard
  have hxs : G.species (Q ∩ u) ⊆ G.species Q := image_subset_image inter_subset_left
  -- the block `B` of `P` holds exactly the species of the cherry `Q ∩ u`, so it is a side of `T`
  -- cutting `α(Q)` into the two cherries
  obtain ⟨hBx, -⟩ := block_structure hT hP hQ.2.1 hc hB hxs hx2 hxB
  show G.geneSides Q = speciesSides T (G.species Q)
  ext A
  rw [mem_geneSides_iff hG hQ (isAnchor_of_mem hu).1 hcard,
    mem_speciesSides_iff hT hQ.2.1 ((isVertexPartition_of_mem hP).mem B hB) hBx hx2]

/-! ### The classes of SQs, by node of the species tree and by anchor LCA -/

/-- The anchor LCA of a quartet is the least common ancestor of three of its genes. -/
private theorem exists_three_lca (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    ∃ T ⊆ Q, #T = 3 ∧ G.lcaOf T = G.anchorLCA Q := by
  have hH := hG.binary.1
  obtain ⟨a₁, a₂, hne, heq⟩ := card_eq_two.1 (card_anchors hG hQ)
  have h₁ := isAnchor_of_mem (show a₁ ∈ G.anchors Q by rw [heq]; exact mem_insert_self _ _)
  have h₂ := isAnchor_of_mem (show a₂ ∈ G.anchors Q by
    rw [heq]; exact mem_insert_of_mem (mem_singleton_self _))
  have hsup : (G.anchors Q).sup id = a₁ ∪ a₂ := by
    rw [heq, sup_insert, sup_singleton]
    rfl
  have hl₁ := lca_inter_anchor hG h₁
  have hl₂ := lca_inter_anchor hG h₂
  -- `R`: the genes of `Q` below the two anchors, with the same least common ancestor `W`
  set R := Q ∩ (a₁ ∪ a₂) with hR
  have hRQ : R ⊆ Q := inter_subset_left
  have h₁R : Q ∩ a₁ ⊆ R := inter_subset_inter_left subset_union_left
  have h₂R : Q ∩ a₂ ⊆ R := inter_subset_inter_left subset_union_right
  have hc₁ := two_le_card_inter hG h₁
  have hc₂ := two_le_card_inter hG h₂
  have hRn : R.Nonempty := card_pos.1 ((by omega : 0 < 2).trans_le (hc₁.trans (card_le_card h₁R)))
  set W := lca G.clusters (a₁ ∪ a₂) with hW_def
  have hlR : lca G.clusters R = W := by
    refine subset_antisymm (lca_mono _ inter_subset_right) (lca_subset (hH.lca_mem hRn) ?_)
    refine union_subset ?_ ?_
    · exact hl₁ ▸ lca_mono _ h₁R
    · exact hl₂ ▸ lca_mono _ h₂R
  have hR3 : 3 ≤ #R := by
    by_contra hlt
    have e₁ : Q ∩ a₁ = R := eq_of_subset_of_card_le h₁R (by omega)
    have e₂ : Q ∩ a₂ = R := eq_of_subset_of_card_le h₂R (by omega)
    exact hne (by rw [← hl₁, ← hl₂, e₁, e₂])
  have hW : W ∈ G.clusters := hlR ▸ hH.lca_mem hRn
  have hRW : R ⊆ W := hlR ▸ subset_lca _ _
  have h2W : 2 ≤ #W := hc₁.trans (card_le_card (h₁R.trans hRW))
  -- two genes of `R` in two children of `W`, and a third gene of `R`
  obtain ⟨r₁, hr₁⟩ := hRn
  obtain ⟨C₁, hC₁, hr₁C⟩ := hH.exists_mem_childClusters h2W (hRW hr₁)
  have hRC : ¬ R ⊆ C₁ := fun h =>
    (mem_childClusters.1 hC₁).2.1.2 (hlR ▸ lca_subset (mem_childClusters.1 hC₁).1 h)
  obtain ⟨r₂, hr₂, hr₂C⟩ := not_subset.1 hRC
  obtain ⟨C₂, hC₂, hr₂C₂⟩ := hH.exists_mem_childClusters h2W (hRW hr₂)
  have hC₁₂ : C₁ ≠ C₂ := fun h => hr₂C (h ▸ hr₂C₂)
  have hlca₂ : lca G.clusters {r₁, r₂} = W :=
    hH.lca_pair_eq_of_mem_childClusters hW hC₁ hC₂ hC₁₂ hr₁C hr₂C₂
  have h₁₂ : r₁ ≠ r₂ := fun h => hr₂C (h ▸ hr₁C)
  obtain ⟨r₃, hr₃⟩ : (R \ {r₁, r₂}).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff {r₁, r₂} R
    have := card_le_two (a := r₁) (b := r₂)
    omega
  obtain ⟨hr₃R, hr₃'⟩ := mem_sdiff.1 hr₃
  simp only [mem_insert, mem_singleton, not_or] at hr₃'
  refine ⟨{r₁, r₂, r₃}, ?_, card_eq_three.2 ⟨r₁, r₂, r₃, h₁₂, Ne.symm hr₃'.1, Ne.symm hr₃'.2, rfl⟩,
    ?_⟩
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact hRQ ‹_›
  · show lca G.clusters {r₁, r₂, r₃} = lca G.clusters ((G.anchors Q).sup id)
    rw [hsup]
    refine subset_antisymm (lca_subset hW ?_) ?_
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact hRW ‹_›
    · have := lca_mono G.clusters (show ({r₁, r₂} : Finset (Fin G.m)) ⊆ {r₁, r₂, r₃} by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz ⊢
        tauto)
      rw [hlca₂] at this
      exact this

/-- The anchor LCA of an SQ is a speciation: it is the least common ancestor of three of its genes
(the proof of Proposition 1). -/
private theorem spec_anchorLCA (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) :
    G.spec (G.anchorLCA Q) = true := by
  obtain ⟨T, hTQ, hT3, hT⟩ := exists_three_lca hG hQ.1
  rw [← hT]
  exact hQ.2.2 T hTQ hT3

/-- The anchor LCA of a quartet is an internal node. -/
private theorem anchorLCA_mem_internal (hG : G.IsTagged) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    G.anchorLCA Q ∈ G.internal := by
  have hH := hG.binary.1
  obtain ⟨a₁, a₂, -, heq⟩ := card_eq_two.1 (card_anchors hG hQ)
  have hm : a₁ ∈ G.anchors Q := by rw [heq]; exact mem_insert_self _ _
  have h₁ := isAnchor_of_mem hm
  have hsub : a₁ ⊆ (G.anchors Q).sup id := le_sup (f := id) hm
  have hn : ((G.anchors Q).sup id).Nonempty :=
    (card_pos.1 (by have := h₁.2.1; omega)).mono hsub
  exact mem_filter.2 ⟨hH.lca_mem hn, h₁.2.1.trans (card_le_card (hsub.trans (subset_lca _ _)))⟩

/-- **Equation (S5).** By Lemmas 1 and 3, each class of matching SQs is mapped from left to exactly
one node of `T`: `q(S, G)` is the sum over the nodes `P` of `T` of the number of classes
`(α_G(Q), w_G(Q))` with `Q →^{w_G(Q)} P`. -/
private theorem plScore_eq_sum (hG : G.IsTagged) {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    G.plScore T = ∑ P ∈ Astral.vertices T,
      #((univ.filter fun Q => G.MapsLeft (G.anchorLCA Q) P Q).image
        fun Q => (G.species Q, G.anchorLCA Q)) := by
  unfold plScore
  rw [← card_biUnion]
  · congr 1
    ext p
    simp only [mem_image, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨Q, ⟨hQs, hM⟩, rfl⟩
      obtain ⟨P, ⟨hP, hml⟩, -⟩ := lemma3 hG hT (mem_filter.1 hQs).2 hM
      exact ⟨P, hP, Q, hml, rfl⟩
    · rintro ⟨P, hP, Q, hml, rfl⟩
      exact ⟨Q, ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hml.1.1⟩, hml.1⟩,
        matches_of_mapsLeft hG hT hP hml⟩, rfl⟩
  · intro P₁ hP₁ P₂ hP₂ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨Q₁, hQ₁, rfl⟩ := mem_image.1 hp₁
    obtain ⟨Q₂, hQ₂, he⟩ := mem_image.1 hp₂
    have h₁ := (mem_filter.1 hQ₁).2
    have h₂ := (mem_filter.1 hQ₂).2
    have hequiv : G.Equivalent Q₁ Q₂ := ⟨(Prod.ext_iff.1 he).1.symm, (Prod.ext_iff.1 he).2.symm⟩
    have h₁' : G.MapsLeft (G.anchorLCA Q₂) P₁ Q₂ := by
      rw [← hequiv.2]
      exact GeneTree.lemma1 hG h₂.1 hequiv h₁
    obtain ⟨P, -, huniq⟩ := lemma3 hG hT h₂.1 (matches_of_mapsLeft hG hT hP₂ h₂)
    exact hne ((huniq P₁ ⟨hP₁, h₁'⟩).trans (huniq P₂ ⟨hP₂, h₂⟩).symm)

/-- **Equation (S6).** By Definition 4, the classes mapped from left to `P` are counted by their
anchor LCA `w`, an internal node, and for each `w` by their sets of species. -/
private theorem card_classes_eq_sum (hG : G.IsTagged) (P : Finset (Finset X)) :
    #((univ.filter fun Q => G.MapsLeft (G.anchorLCA Q) P Q).image
        fun Q => (G.species Q, G.anchorLCA Q)) =
      ∑ w ∈ G.internal, #((univ.filter (G.MapsLeft w P)).image G.species) := by
  have heq : ((univ.filter fun Q => G.MapsLeft (G.anchorLCA Q) P Q).image
      fun Q => (G.species Q, G.anchorLCA Q)) = G.internal.biUnion
        fun w => ((univ.filter (G.MapsLeft w P)).image G.species).image fun a => (a, w) := by
    ext ⟨a, w⟩
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_biUnion, Prod.mk.injEq]
    constructor
    · rintro ⟨Q, hQ, rfl, rfl⟩
      exact ⟨G.anchorLCA Q, anchorLCA_mem_internal hG hQ.1.1, G.species Q, ⟨Q, hQ, rfl⟩, rfl, rfl⟩
    · rintro ⟨w', -, a', ⟨Q, hQ, rfl⟩, rfl, rfl⟩
      exact ⟨Q, by rw [hQ.2.1]; exact hQ, rfl, hQ.2.1⟩
  rw [heq, card_biUnion]
  · exact sum_congr rfl fun w _ => card_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · intro w₁ _ w₂ _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨a, -, rfl⟩ := mem_image.1 hp₁
    obtain ⟨b, -, he⟩ := mem_image.1 hp₂
    exact hne (Prod.mk.inj he).2.symm

/-- **Equation (S7).** A duplication node is the anchor LCA of no SQ, so no class is mapped from
left with it. -/
private theorem card_eq_mul_spec (hG : G.IsTagged) (P : Finset (Finset X))
    (w : Finset (Fin G.m)) :
    (#((univ.filter (G.MapsLeft w P)).image G.species) : ℝ) =
      #((univ.filter (G.MapsLeft w P)).image G.species) * if G.spec w then 1 else 0 := by
  by_cases hs : G.spec w
  · simp [hs]
  · have : univ.filter (G.MapsLeft w P) = ∅ :=
      filter_eq_empty_iff.2 fun Q _ hQ => hs (hQ.2.1 ▸ spec_anchorLCA hG hQ.1)
    simp [this]

end GeneTree

/-! ### `w_pro` and the numberings of the parts -/

omit [Fintype X] [DecidableEq X] in
private theorem univ_perm_three : (univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
  refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

omit [Fintype X] [DecidableEq X] in
/-- The six permutations of `{1, 2, 3}`. -/
private theorem sum_perm_three {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ σ, f σ = f 1 + f (Equiv.swap 1 2) + f (Equiv.swap 0 1) +
      f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) +
        f (Equiv.swap 0 2) := by
  rw [univ_perm_three, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  abel

omit [Fintype X] in
/-- `QI_pro(P, M)` sums over all the numberings of the parts of `P`, so it does not depend on the
numbering of `P`. -/
private theorem qiPro_perm (P : Fin 3 → Finset X) (σ : Equiv.Perm (Fin 3))
    (M₁ M₂ M₃ : Finset X) :
    qiPro (P (σ 0)) (P (σ 1)) (P (σ 2)) M₁ M₂ M₃ = qiPro (P 0) (P 1) (P 2) M₁ M₂ M₃ := by
  have hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3))) := mem_univ σ
  rw [univ_perm_three] at hσ
  simp only [mem_insert, mem_singleton] at hσ
  unfold qiPro
  simp only [sum_perm_three, Equiv.Perm.mul_apply]
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Equiv.swap_apply_of_ne_of_ne] <;> ring

set_option linter.unusedSectionVars false in
/-- `w_pro` does not depend on the numbering of the parts of the tripartition. -/
theorem wPro_perm {k : ℕ} (𝒢 : Fin k → GeneTree X) (P : Fin 3 → Finset X)
    (σ : Equiv.Perm (Fin 3)) :
    wPro 𝒢 (P (σ 0)) (P (σ 1)) (P (σ 2)) = wPro 𝒢 (P 0) (P 1) (P 2) := by
  unfold wPro GeneTree.qiProNode
  simp only [qiPro_perm]

/-- On a node with three parts, `w_pro` of the node is `w_pro` of any numbering of its parts. -/
theorem wProNode_eq {k : ℕ} (𝒢 : Fin k → GeneTree X) {P₁ P₂ P₃ : Finset X} (h₁₂ : P₁ ≠ P₂)
    (h₁₃ : P₁ ≠ P₃) (h₂₃ : P₂ ≠ P₃) : wProNode 𝒢 {P₁, P₂, P₃} = wPro 𝒢 P₁ P₂ P₃ := by
  have e₀₁ : ∀ a b c, wPro 𝒢 b a c = wPro 𝒢 a b c := fun a b c => by
    simpa [Equiv.swap_apply_of_ne_of_ne] using wPro_perm 𝒢 ![a, b, c] (Equiv.swap 0 1)
  have e₁₂ : ∀ a b c, wPro 𝒢 a c b = wPro 𝒢 a b c := fun a b c => by
    simpa [Equiv.swap_apply_of_ne_of_ne] using wPro_perm 𝒢 ![a, b, c] (Equiv.swap 1 2)
  have := h₁₂.symm
  have := h₁₃.symm
  have := h₂₃.symm
  rw [wProNode, Astral.orderings_three h₁₂ h₁₃ h₂₃, sum_insert (by simp_all),
    sum_insert (by simp_all), sum_insert (by simp_all), sum_insert (by simp_all),
    sum_insert (by simp_all), sum_singleton]
  simp only
  rw [e₁₂ P₁ P₂ P₃, e₀₁ P₁ P₂ P₃, e₁₂ P₂ P₁ P₃, e₀₁ P₁ P₂ P₃, e₀₁ P₁ P₃ P₂, e₁₂ P₁ P₂ P₃,
    e₀₁ P₂ P₃ P₁, e₁₂ P₂ P₁ P₃, e₀₁ P₁ P₂ P₃]
  ring

/-- **Lemma 4** (`lemma4`). The per-locus quartet score of a binary species tree `T` is the sum of
the weights `w_pro` of its nodes: `q(S, 𝒢) = Σ_{P ∈ P(S)} w_pro(P)`. -/
theorem lemma4 {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (plScore 𝒢 T : ℝ) = ∑ P ∈ Astral.vertices T, wProNode 𝒢 P := by
  -- (S3)-(S7), for each gene tree
  have hS : ∀ i, ((𝒢 i).plScore T : ℝ) = ∑ P ∈ Astral.vertices T, ∑ w ∈ (𝒢 i).internal,
      (#(((univ.filter ((𝒢 i).MapsLeft w P)).image (𝒢 i).species)) : ℝ) *
        if (𝒢 i).spec w then 1 else 0 := by
    intro i
    rw [GeneTree.plScore_eq_sum (h𝒢 i) hT, Nat.cast_sum]
    refine sum_congr rfl fun P _ => ?_
    rw [GeneTree.card_classes_eq_sum (h𝒢 i) P, Nat.cast_sum]
    exact sum_congr rfl fun w _ => GeneTree.card_eq_mul_spec (h𝒢 i) P w
  rw [AstralPro.plScore, Nat.cast_sum, sum_congr rfl fun i _ => hS i, sum_comm]
  refine sum_congr rfl fun P hP => ?_
  -- (S8) by Lemma 2, on the node `P = (P₁|P₂|P₃)`, and (S9)
  have hV := GeneTree.isVertexPartition_of_mem hP
  obtain ⟨P₁, P₂, P₃, h₁₂, h₁₃, h₂₃, rfl⟩ :=
    card_eq_three.1 (Astral.card_eq_three_of_mem_vertices hT hP)
  have hU := hT.isUnrootedTree
  have htri : IsTripartition P₁ P₂ P₃ :=
    { nonempty₁ := hU.nonempty_of_mem (hV.mem P₁ (by simp))
      nonempty₂ := hU.nonempty_of_mem (hV.mem P₂ (by simp))
      nonempty₃ := hU.nonempty_of_mem (hV.mem P₃ (by simp))
      disjoint₁₂ := hV.pairwiseDisjoint P₁ (by simp) P₂ (by simp) h₁₂
      disjoint₁₃ := hV.pairwiseDisjoint P₁ (by simp) P₃ (by simp) h₁₃
      disjoint₂₃ := hV.pairwiseDisjoint P₂ (by simp) P₃ (by simp) h₂₃
      cover := by simpa [sup_insert, sup_singleton, union_assoc] using hV.cover }
  rw [wProNode_eq 𝒢 h₁₂ h₁₃ h₂₃]
  unfold wPro
  refine sum_congr rfl fun i _ => sum_congr rfl fun w hw => ?_
  by_cases hs : (𝒢 i).spec w
  · rw [GeneTree.lemma2 (h𝒢 i) hw hs htri]
  · simp [hs]

end AstralPro
