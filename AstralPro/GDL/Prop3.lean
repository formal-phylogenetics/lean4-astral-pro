module

public import AstralPro.GDL.Model
public import AstralPro.GDL.Law
public import AstralPro.Algorithm.TagAndRoot
public import AstralPro.Score.Quartets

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

The observed gene tree is read from the events of the history (`GDLModel.events`): the genes below
an event occupy an interval of positions, split by those of its left side. Induction on the history
shows that these intervals form a binary hierarchy whose speciations have the species of their two
sides below the two children of their node, with the node where each event happened as the
reconciliation.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology
open AstralProChallenge (IsGDLSample)
open AstralProChallenge.GDLModel (edgeProb genes events toFin)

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

omit [Fintype X] in
/-- A nonempty proper subset `Y` of a set `s` of four elements that is compatible with the pair
`P ⊆ s` is a singleton, the complement of a singleton, `P` or the complement of `P` in `s`. -/
private theorem prop3_cases_of_compat {s P Y : Finset X} (hs : #s = 4) (hP : P ⊆ s) (hP2 : #P = 2)
    (hYs : Y ⊆ s) (hY : Y.Nonempty) (hsY : ¬ s ⊆ Y)
    (hc : Y ⊆ P ∨ P ⊆ Y ∨ Disjoint Y P ∨ s ⊆ Y ∪ P) :
    (∃ y ∈ s, Y = {y}) ∨ (∃ y ∈ s, Y = s \ {y}) ∨ Y = P ∨ Y = s \ P := by
  have hY0 : 0 < #Y := card_pos.2 hY
  have hY4 : #Y < 4 := by
    rw [← hs]
    exact card_lt_card (ssubset_of_subset_not_subset hYs hsY)
  have hsP : #(s \ P) = 2 := by rw [card_sdiff_of_subset hP, hs, hP2]
  rcases (by omega : #Y = 1 ∨ #Y = 2 ∨ #Y = 3) with h1 | h2 | h3
  · obtain ⟨y, rfl⟩ := card_eq_one.1 h1
    exact Or.inl ⟨y, hYs (mem_singleton_self y), rfl⟩
  · right; right
    rcases hc with hc | hc | hc | hc
    · exact Or.inl (eq_of_subset_of_card_le hc (by omega))
    · exact Or.inl (eq_of_subset_of_card_le hc (by omega)).symm
    · refine Or.inr (eq_of_subset_of_card_le (fun x hx => ?_) (by omega))
      exact Finset.mem_sdiff.2 ⟨hYs hx, disjoint_left.1 hc hx⟩
    · refine Or.inr (eq_of_subset_of_card_le (fun x hx => ?_) (by omega)).symm
      obtain ⟨hxs, hxP⟩ := Finset.mem_sdiff.1 hx
      exact (mem_union.1 (hc hxs)).resolve_right hxP
  · have h1 : #(s \ Y) = 1 := by rw [card_sdiff_of_subset hYs, hs, h3]
    obtain ⟨y, hy⟩ := card_eq_one.1 h1
    refine Or.inr (Or.inl ⟨y, (Finset.mem_sdiff.1 (hy ▸ mem_singleton_self y)).1, ?_⟩)
    rw [← hy, Finset.sdiff_sdiff_eq_self hYs]

omit [Fintype X] in
/-- The species of the genes of `Q` outside `C`, when the labels are injective on `Q`. -/
private theorem prop3_species_sdiff {G : GeneTree X} {Q : Finset (Fin G.m)}
    (hinj : Set.InjOn G.label Q) (C : Finset (Fin G.m)) :
    G.species (Q \ C) = G.species Q \ G.species (C ∩ Q) := by
  refine Finset.ext fun z => ?_
  simp only [GeneTree.species, mem_image, Finset.mem_sdiff, mem_inter, not_exists, not_and]
  constructor
  · rintro ⟨q, ⟨hqQ, hqC⟩, rfl⟩
    refine ⟨⟨q, hqQ, rfl⟩, fun q' hq' he => hqC ?_⟩
    rw [← hinj hq'.2 hqQ he]
    exact hq'.1
  · rintro ⟨⟨q, hqQ, rfl⟩, h⟩
    exact ⟨q, ⟨hqQ, fun hqC => h q ⟨hqC, hqQ⟩ rfl⟩, rfl⟩

/-- **`Ω(G|Q)` and `S|α_G(Q)` from their split.** If a cluster of the gene tree holds `a, b` and not
`c, d`, and a cluster of the species tree holds the species of `a, b` and not those of `c, d`, the
two trees on the species of `Q = {a, b, c, d}` have the same sides: the singletons, their
complements, and the two sides of `α(a)α(b)|α(c)α(d)`. -/
private theorem prop3_matches_of_cherry {G : GeneTree X} (hG : IsHierarchy G.clusters)
    {σ : Finset (Finset X)} (hσ : IsHierarchy σ) {a b c d : Fin G.m}
    (hs : #(G.species {a, b, c, d}) = 4)
    {C : Finset (Fin G.m)} (hC : C ∈ G.clusters) (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∉ C)
    (hdC : d ∉ C) {A : Finset X} (hA : A ∈ σ) (haA : G.label a ∈ A) (hbA : G.label b ∈ A)
    (hcA : G.label c ∉ A) (hdA : G.label d ∉ A) :
    G.Matches (unroot σ) {a, b, c, d} := by
  set Q : Finset (Fin G.m) := {a, b, c, d}
  have hsQ : G.species Q = {G.label a, G.label b, G.label c, G.label d} := by
    simp [Q, GeneTree.species, image_insert]
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four (hsQ ▸ hs)
  have hQ4 : #Q = 4 := by
    have h1 : #(G.species Q) ≤ #Q := card_image_le
    have h2 : #Q ≤ 4 := card_le_four
    omega
  have hinj : Set.InjOn G.label Q := card_image_iff.1 (by
    change #(G.species Q) = #Q
    omega)
  set s := G.species Q
  set P : Finset X := {G.label a, G.label b}
  have hcQ : c ∈ Q := by simp [Q]
  have hCQ : C ∩ Q = {a, b} := by
    refine Finset.ext fun x => ?_
    simp only [mem_inter, Q, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx hcC
      · exact absurd hx hdC
    · rintro (rfl | rfl)
      · exact ⟨haC, Or.inl rfl⟩
      · exact ⟨hbC, Or.inr (Or.inl rfl)⟩
  have hPs : P ⊆ s := by
    rw [hsQ]
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx ⊢
    tauto
  have hP2 : #P = 2 := card_pair hab
  have hspC : G.species (C ∩ Q) = P := by
    rw [hCQ]
    simp [GeneTree.species, P, image_insert]
  have hAs : A ∩ s = P := by
    rw [hsQ]
    refine Finset.ext fun x => ?_
    simp only [mem_inter, mem_insert, mem_singleton, P]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx hcA
      · exact absurd hx hdA
    · rintro (rfl | rfl)
      · exact ⟨haA, Or.inl rfl⟩
      · exact ⟨hbA, Or.inr (Or.inl rfl)⟩
  have hAu : A ≠ univ := fun h => hcA (h ▸ mem_univ _)
  have hAT : A ∈ unroot σ := mem_unroot.2 (Or.inl ⟨hA, hAu⟩)
  -- the predicate of compatibility with `P`, on the subsets of `s`
  let K : Finset X → Prop := fun Y =>
    Y ⊆ s ∧ Y.Nonempty ∧ ¬ s ⊆ Y ∧ (Y ⊆ P ∨ P ⊆ Y ∨ Disjoint Y P ∨ s ⊆ Y ∪ P)
  have hs4 : #s = 4 := hs
  -- the sides of the gene tree
  have hgene : ∀ Y, Y ∈ G.geneSides Q ↔ K Y := by
    intro Y
    simp only [GeneTree.geneSides, mem_union, mem_image, mem_filter]
    constructor
    · rintro (⟨C', ⟨hC', hne, hQC'⟩, rfl⟩ | ⟨C', ⟨hC', hne, hQC'⟩, rfl⟩)
      · obtain ⟨q, hqQ, hqC'⟩ := not_subset.1 hQC'
        refine ⟨image_subset_image inter_subset_right, hne.image _, fun hsub => ?_, ?_⟩
        · obtain ⟨q', hq', he⟩ := mem_image.1 (hsub (mem_image_of_mem G.label hqQ))
          rw [hinj (mem_inter.1 hq').2 hqQ he] at hq'
          exact hqC' (mem_inter.1 hq').1
        · rcases hG.2.2.2 C' hC' C hC with h | h | h
          · exact Or.inl (hspC ▸ image_subset_image (inter_subset_inter_right h))
          · exact Or.inr (Or.inl (hspC ▸ image_subset_image (inter_subset_inter_right h)))
          · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun z hz hzP => ?_)))
            obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
            rw [← hspC] at hzP
            obtain ⟨q', hq', he⟩ := mem_image.1 hzP
            rw [hinj (mem_inter.1 hq').2 (mem_inter.1 hq).2 he] at hq'
            exact disjoint_left.1 h (mem_inter.1 hq).1 (mem_inter.1 hq').1
      · obtain ⟨q, hq⟩ := hne
        rw [prop3_species_sdiff hinj]
        refine ⟨sdiff_subset, ?_, fun hsub => ?_, ?_⟩
        · obtain ⟨q', hq'Q, hq'C'⟩ := not_subset.1 hQC'
          refine ⟨G.label q', Finset.mem_sdiff.2 ⟨mem_image_of_mem _ hq'Q, fun h' => ?_⟩⟩
          obtain ⟨q'', hq'', he⟩ := mem_image.1 h'
          rw [hinj (mem_inter.1 hq'').2 hq'Q he] at hq''
          exact hq'C' (mem_inter.1 hq'').1
        · exact (Finset.mem_sdiff.1 (hsub (mem_image_of_mem G.label (mem_inter.1 hq).2))).2
            (mem_image_of_mem _ hq)
        · rcases hG.2.2.2 C' hC' C hC with h | h | h
          · refine Or.inr (Or.inr (Or.inr fun z hz => ?_))
            by_cases hzP : z ∈ P
            · exact mem_union_right _ hzP
            · refine mem_union_left _ (Finset.mem_sdiff.2 ⟨hz, fun hz' => hzP ?_⟩)
              rw [← hspC]
              exact image_subset_image (inter_subset_inter_right h) hz'
          · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun z hz hzP => ?_)))
            rw [← hspC] at hzP
            exact (Finset.mem_sdiff.1 hz).2 (image_subset_image (inter_subset_inter_right h) hzP)
          · refine Or.inr (Or.inl fun z hzP => Finset.mem_sdiff.2 ⟨hPs hzP, fun hz' => ?_⟩)
            rw [← hspC] at hzP
            obtain ⟨q, hq, rfl⟩ := mem_image.1 hzP
            obtain ⟨q', hq', he⟩ := mem_image.1 hz'
            rw [hinj (mem_inter.1 hq').2 (mem_inter.1 hq).2 he] at hq'
            exact disjoint_left.1 h (mem_inter.1 hq').1 (mem_inter.1 hq).1
    · rintro ⟨hYs, hY, hsY, hc⟩
      rcases prop3_cases_of_compat hs4 hPs hP2 hYs hY hsY hc with
        ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | rfl | rfl
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        have hxQ : {x} ∩ Q = {x} := inter_eq_left.2 (singleton_subset_iff.2 hx)
        refine Or.inl ⟨{x}, ⟨hG.2.1 x, by rw [hxQ]; exact singleton_nonempty x, fun h => ?_⟩, ?_⟩
        · have := card_le_card h
          rw [hQ4, card_singleton] at this
          omega
        · rw [hxQ]
          simp [GeneTree.species]
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        have hxQ : {x} ∩ Q = {x} := inter_eq_left.2 (singleton_subset_iff.2 hx)
        refine Or.inr ⟨{x}, ⟨hG.2.1 x, by rw [hxQ]; exact singleton_nonempty x, fun h => ?_⟩, ?_⟩
        · have := card_le_card h
          rw [hQ4, card_singleton] at this
          omega
        · rw [prop3_species_sdiff hinj, hxQ]
          simp only [GeneTree.species, image_singleton]
          rfl
      · exact Or.inl ⟨C, ⟨hC, by rw [hCQ]; exact insert_nonempty _ _,
          fun h => hcC (h hcQ)⟩, hspC⟩
      · exact Or.inr ⟨C, ⟨hC, by rw [hCQ]; exact insert_nonempty _ _,
          fun h => hcC (h hcQ)⟩, by rw [prop3_species_sdiff hinj, hspC]⟩
  -- the sides of the species tree
  have hspecies : ∀ Y, Y ∈ speciesSides (unroot σ) s ↔ K Y := by
    intro Y
    simp only [speciesSides, mem_image, mem_filter]
    constructor
    · rintro ⟨A', ⟨hA', hne, hsA'⟩, rfl⟩
      obtain ⟨z, hz⟩ := hsA'
      refine ⟨inter_subset_right, hne, fun h => (Finset.mem_sdiff.1 hz).2
        (mem_inter.1 (h (Finset.mem_sdiff.1 hz).1)).1, ?_⟩
      rcases hσ.compatible_of_mem_unroot hA' hAT with h | h | h | h
      · exact Or.inl (hAs ▸ inter_subset_inter_right h)
      · exact Or.inr (Or.inl (hAs ▸ inter_subset_inter_right h))
      · exact Or.inr (Or.inr (Or.inl (hAs ▸ disjoint_of_subset_left inter_subset_left
          (disjoint_of_subset_right inter_subset_left h))))
      · refine Or.inr (Or.inr (Or.inr fun z hz => ?_))
        rw [← hAs]
        rcases mem_union.1 (h ▸ mem_univ z : z ∈ A' ∪ A) with hz' | hz'
        · exact mem_union_left _ (mem_inter.2 ⟨hz', hz⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨hz', hz⟩)
    · rintro ⟨hYs, hY, hsY, hc⟩
      rcases prop3_cases_of_compat hs4 hPs hP2 hYs hY hsY hc with
        ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | rfl | rfl
      · obtain ⟨z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < #s) y
        have hyT : {y} ∈ unroot σ :=
          mem_unroot.2 (Or.inl ⟨hσ.2.1 y, fun h => hzy (by
            simpa using (h ▸ mem_univ z : z ∈ ({y} : Finset X)))⟩)
        refine ⟨{y}, ⟨hyT, ?_, ⟨z, ?_⟩⟩, ?_⟩
        · exact ⟨y, mem_inter.2 ⟨mem_singleton_self y, hy⟩⟩
        · simpa [hz] using hzy
        · refine Finset.ext fun x => ?_; simp only [mem_inter, mem_singleton]; constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, hy⟩
      · obtain ⟨z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < #s) y
        have hyT : {y} ∈ unroot σ :=
          mem_unroot.2 (Or.inl ⟨hσ.2.1 y, fun h => hzy (by
            simpa using (h ▸ mem_univ z : z ∈ ({y} : Finset X)))⟩)
        refine ⟨{y}ᶜ, ⟨compl_mem_unroot.2 hyT, ⟨z, ?_⟩, ⟨y, ?_⟩⟩, ?_⟩
        · simpa [hz] using hzy
        · simpa using hy
        · refine Finset.ext fun x => ?_; simp [and_comm]
      · exact ⟨A, ⟨hAT, by rw [hAs]; exact insert_nonempty _ _,
          ⟨G.label c, Finset.mem_sdiff.2 ⟨by rw [hsQ]; simp, hcA⟩⟩⟩, hAs⟩
      · refine ⟨Aᶜ, ⟨compl_mem_unroot.2 hAT, ⟨G.label c, ?_⟩, ⟨G.label a, ?_⟩⟩, ?_⟩
        · exact mem_inter.2 ⟨mem_compl.2 hcA, by rw [hsQ]; simp⟩
        · exact Finset.mem_sdiff.2 ⟨hPs (by simp [P]), fun h => mem_compl.1 h haA⟩
        · rw [← hAs]
          refine Finset.ext fun x => ?_
          simp only [mem_inter, mem_compl, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.2, fun h' => h.1 h'.1⟩, fun h => ⟨fun h' => h.2 ⟨h', h.1⟩, h.1⟩⟩
  show G.geneSides Q = speciesSides (unroot σ) s
  refine Finset.ext fun Y => ?_
  rw [hgene, hspecies]

omit [Fintype X] in
/-- The children of an internal node of a tagged tree are its left and right children. -/
private theorem prop3_childClusters {G : GeneTree X} (hG : G.IsTagged) {U : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h2 : 2 ≤ #U) :
    childClusters G.clusters U = {G.left U, G.right U} := by
  obtain ⟨B, hB, C, hC, hBC, hBCU⟩ := hG.binary.2 U hU h2
  have hch := hG.binary.1.childClusters_eq_pair hB hC hBC hBCU
  have hl := hG.left_mem U hU h2
  rw [hch, mem_insert, mem_singleton] at hl
  rcases hl with hl | hl
  · have hr : G.right U = C := by
      rw [GeneTree.right, hl, ← hBCU, union_sdiff_left, sdiff_eq_self_of_disjoint hBC.symm]
    rw [hch, hl, hr]
  · have hr : G.right U = B := by
      rw [GeneTree.right, hl, ← hBCU, union_sdiff_right, sdiff_eq_self_of_disjoint hBC]
    rw [hch, hl, hr, pair_comm]

/-- The two children of a speciation go below two different children of its node of the species
tree, so the nodes of the species tree that they correspond to are disjoint. -/
private theorem prop3_disjoint_of_spec {G : GeneTree X} (hG : G.IsTagged)
    {σ : Finset (Finset X)} (hσ : IsHierarchy σ) {ρ : Finset (Fin G.m) → Finset X}
    (hρ : G.IsReconciled σ ρ) {U : Finset (Fin G.m)} (hU : U ∈ G.clusters) (h2 : 2 ≤ #U)
    (hs : G.spec U = true) {U₁ U₂ : Finset (Fin G.m)} (h₁ : U₁ ∈ childClusters G.clusters U)
    (h₂ : U₂ ∈ childClusters G.clusters U) (hne : U₁ ≠ U₂) : Disjoint (ρ U₁) (ρ U₂) := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hA, hl, hr⟩ := hρ.spec U (mem_filter.2 ⟨hU, h2⟩) hs
  have hd : Disjoint (ρ (G.left U)) (ρ (G.right U)) :=
    disjoint_of_subset_left hl (disjoint_of_subset_right hr
      (hσ.disjoint_of_mem_childClusters hA₁ hA₂ hA))
  rw [prop3_childClusters hG hU h2, mem_insert, mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact absurd rfl hne
  · exact hd
  · exact hd.symm
  · exact absurd rfl hne

/-- **Proposition 3, from a reconciliation** (`prop3:reconciled`). Every SQ of a tagged gene tree reconciled with
the rooted species tree `σ` has the topology of `σ`.

The supplement's proof. Let `Ω(G|Q)` have the topology `ab|cd`, let `w_G` be the anchor LCA of `Q`
(the least common ancestor of `a` and `c`), `u_G ∋ a, b` and `v_G ∋ c` its children, and `u_S`,
`v_S`, `w_S` their nodes in `σ`, with `α_G(u_G) ⊆ u_S`. As `w_G` is a speciation, `u_S` and `v_S`
are below different children of `w_S`. If `Q ⊥ G`, then `c, d ∈ v_G`. If `Q ◁ G`, then `d ∉ w_G`
and the least common ancestor of `d` and `w_G` is a speciation, so `α(d)` and `w_S ⊇ u_S` are below
different children of its node. Either way `u_S` holds `α(a), α(b)` and not `α(c), α(d)`, so `σ`
has the split `α(a)α(b)|α(c)α(d)`. The supplement uses without saying it that the least common
ancestor of `d` and `w_G` is a speciation; it is the least common ancestor of `a, c, d`, a speciation
since `Q` is an SQ (E10 in the report). -/
theorem prop3_of_isReconciled {G : GeneTree X} (hG : G.IsTagged) {σ : Finset (Finset X)}
    (hσ : IsHierarchy σ) {ρ : Finset (Fin G.m) → Finset X} (hρ : G.IsReconciled σ ρ)
    {Q : Finset (Fin G.m)} (hQ : G.IsSQ Q) : G.Matches (unroot σ) Q := by
  have hH : IsHierarchy G.clusters := hG.binary.1
  -- `α_G(u_G) ⊆ L_S(u_S)`
  have hsub : ∀ U ∈ G.clusters, ∀ g ∈ U, G.label g ∈ ρ U := fun U hU g hg => by
    have := hρ.mono {g} (hH.2.1 g) U hU (singleton_subset_iff.2 hg)
    rw [hρ.leaf] at this
    exact this (mem_singleton_self _)
  obtain ⟨hQ4, hs4, hspec⟩ := hQ
  have htrace : ∀ T ∈ traceForest Q G.clusters, ∃ C ∈ G.clusters, C ∩ Q = T := fun T hT => by
    obtain ⟨C, hC, hCT⟩ := mem_image.1 hT
    exact ⟨C, (mem_filter.1 hC).1, hCT⟩
  -- `Ω(G|Q)` has the topology `ab|cd`: unbalanced, `(((a, b), c), d)`, or balanced
  obtain ⟨a, b, c, d, rfl, hr⟩ : ∃ a b c d, Q = {a, b, c, d} ∧
      ((∃ C ∈ G.clusters, C ∩ Q = {a, b}) ∧ ((∃ C ∈ G.clusters, C ∩ Q = {a, b, c}) ∨
        (∃ C ∈ G.clusters, C ∩ Q = {c, d}))) := by
    rcases GeneTree.topologies hG hQ4 with ⟨-, a, b, c, d, hQ, hr⟩ | ⟨-, a, b, c, d, hQ, hr⟩
    · exact ⟨a, b, c, d, hQ, htrace _ (by rw [hr]; simp),
        Or.inl (htrace _ (by rw [hr]; simp))⟩
    · exact ⟨a, b, c, d, hQ, htrace _ (by rw [hr]; simp),
        Or.inr (htrace _ (by rw [hr]; simp))⟩
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four hQ4
  have hmemQ : ∀ {C : Finset (Fin G.m)} {T : Finset (Fin G.m)}, C ∩ {a, b, c, d} = T →
      ∀ x ∈ ({a, b, c, d} : Finset (Fin G.m)), (x ∈ C ↔ x ∈ T) := by
    rintro C T rfl x hx
    rw [mem_inter]
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  obtain ⟨⟨C₀, hC₀, hC₀Q⟩, hr⟩ := hr
  have haC₀ : a ∈ C₀ := (hmemQ hC₀Q a (by simp)).2 (by simp)
  have hbC₀ : b ∈ C₀ := (hmemQ hC₀Q b (by simp)).2 (by simp)
  have hcC₀ : c ∉ C₀ := fun h => by
    have := (hmemQ hC₀Q c (by simp)).1 h
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact hac h'.symm
    · exact hbc h'.symm
  -- the anchor LCA `w_G` of `Q`, the least common ancestor of `a` and `c`, and its children `u_G`
  -- (with `a`) and `v_G` (with `c`)
  set w := lca G.clusters {a, c}
  have hw : w ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
  have haw : a ∈ w := subset_lca _ _ (by simp)
  have hcw : c ∈ w := subset_lca _ _ (by simp)
  have h2w : 2 ≤ #w := by
    have := card_le_card (insert_subset haw (singleton_subset_iff.2 hcw))
    rwa [card_pair hac] at this
  obtain ⟨u, hu, hau⟩ := hH.exists_mem_childClusters h2w haw
  obtain ⟨v, hv, hcv⟩ := hH.exists_mem_childClusters h2w hcw
  have huv : u ≠ v := by
    rintro rfl
    have : w ⊆ u :=
      lca_subset (mem_childClusters.1 hu).1 (insert_subset hau (singleton_subset_iff.2 hcv))
    exact not_subset_of_ssubset (mem_childClusters.1 hu).2.1 this
  have hdisj_uv : Disjoint u v := hH.disjoint_of_mem_childClusters hu hv huv
  -- `C₀ ⊂ w`, so `a, b ∈ u_G`
  have hC₀w : C₀ ⊂ w := by
    rcases hH.subset_or_subset_of_mem hC₀ hw haC₀ haw with h | h
    · exact ssubset_of_subset_not_subset h fun h' => hcC₀ (h' hcw)
    · exact absurd (h hcw) hcC₀
  have hC₀u : C₀ ⊆ u :=
    hH.subset_of_mem_childClusters hu hC₀ hC₀w (not_disjoint_iff.2 ⟨a, hau, haC₀⟩)
  have hbu : b ∈ u := hC₀u hbC₀
  have hcu : c ∉ u := fun h => disjoint_left.1 hdisj_uv h hcv
  -- `w_G` is a speciation: it is the least common ancestor of `a, b, c`
  have hspec_w : G.spec w = true := by
    have hlca : lca G.clusters {a, b, c} = w := by
      refine Subset.antisymm (lca_subset hw ?_) (lca_mono _ ?_)
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact haw
        · exact (mem_childClusters.1 hu).2.1.subset hbu
        · exact hcw
      · intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have := hspec {a, b, c} (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
    rwa [GeneTree.lcaOf, hlca] at this
  -- `u_S` and `v_S` are below different children of `w_S`
  have hρuv : Disjoint (ρ u) (ρ v) := prop3_disjoint_of_spec hG hσ hρ hw h2w hspec_w hu hv huv
  have huG : u ∈ G.clusters := (mem_childClusters.1 hu).1
  have hvG : v ∈ G.clusters := (mem_childClusters.1 hv).1
  have hρc : G.label c ∉ ρ u := fun h => disjoint_left.1 hρuv h (hsub v hvG c hcv)
  have hd : d ∉ u ∧ G.label d ∉ ρ u := by
    rcases hr with ⟨C₁, hC₁, hC₁Q⟩ | ⟨C₂, hC₂, hC₂Q⟩
    · -- `Q ◁ G`: `d` is not below `w_G`; the LCA of `d` and `w_G` is a speciation
      have hdC₁ : d ∉ C₁ := fun h => by
        have := (hmemQ hC₁Q d (by simp)).1 h
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h'
        · exact had h'.symm
        · exact hbd h'.symm
        · exact hcd h'.symm
      have hwC₁ : w ⊆ C₁ := lca_subset hC₁ (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hmemQ hC₁Q x (by simp)).2 (by simp)
        · exact (hmemQ hC₁Q x (by simp)).2 (by simp))
      have hdw : d ∉ w := fun h => hdC₁ (hwC₁ h)
      set z := lca G.clusters (insert d w)
      have hz : z ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
      have hwz : insert d w ⊆ z := subset_lca _ _
      have hdz : d ∈ z := hwz (mem_insert_self _ _)
      have hwz' : w ⊂ z :=
        ssubset_of_subset_not_subset ((subset_insert _ _).trans hwz) fun h => hdw (h hdz)
      have h2z : 2 ≤ #z := by
        have := card_le_card hwz'.subset
        omega
      have hspec_z : G.spec z = true := by
        have hlca : lca G.clusters {a, c, d} = z := by
          have hm : lca G.clusters {a, c, d} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
          refine Subset.antisymm (lca_subset hz ?_) (lca_subset hm ?_)
          · intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hwz (mem_insert_of_mem haw)
            · exact hwz (mem_insert_of_mem hcw)
            · exact hdz
          · refine insert_subset (subset_lca _ _ (by simp)) ?_
            exact (lca_mono _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto))
        have := hspec {a, c, d}
          (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
          (card_eq_three.2 ⟨a, c, d, hac, had, hcd, rfl⟩)
        rwa [GeneTree.lcaOf, hlca] at this
      obtain ⟨z₁, hz₁, hwz₁⟩ := hH.exists_mem_childClusters_superset hw hwz'
      obtain ⟨z₂, hz₂, hdz₂⟩ := hH.exists_mem_childClusters h2z hdz
      have hz₁₂ : z₁ ≠ z₂ := by
        rintro rfl
        have : z ⊆ z₁ := lca_subset (mem_childClusters.1 hz₁).1 (insert_subset hdz₂ hwz₁)
        exact not_subset_of_ssubset (mem_childClusters.1 hz₁).2.1 this
      have hρz : Disjoint (ρ z₁) (ρ z₂) :=
        prop3_disjoint_of_spec hG hσ hρ hz h2z hspec_z hz₁ hz₂ hz₁₂
      have hρw : ρ w ⊆ ρ z₁ := hρ.mono w hw z₁ (mem_childClusters.1 hz₁).1 hwz₁
      have hρu : ρ u ⊆ ρ w := hρ.mono u huG w hw (mem_childClusters.1 hu).2.1.subset
      refine ⟨fun h => hdw ((mem_childClusters.1 hu).2.1.subset h), fun h => ?_⟩
      exact disjoint_left.1 hρz (hρw (hρu h)) (hsub z₂ (mem_childClusters.1 hz₂).1 d hdz₂)
    · -- `Q ⊥ G`: `c, d ∈ v_G`
      have hcC₂ : c ∈ C₂ := (hmemQ hC₂Q c (by simp)).2 (by simp)
      have hdC₂ : d ∈ C₂ := (hmemQ hC₂Q d (by simp)).2 (by simp)
      have haC₂ : a ∉ C₂ := fun h => by
        have := (hmemQ hC₂Q a (by simp)).1 h
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h'
        · exact hac h'
        · exact had h'
      have hC₂w : C₂ ⊂ w := by
        rcases hH.subset_or_subset_of_mem hC₂ hw hcC₂ hcw with h | h
        · exact ssubset_of_subset_not_subset h fun h' => haC₂ (h' haw)
        · exact absurd (h haw) haC₂
      have hC₂v : C₂ ⊆ v :=
        hH.subset_of_mem_childClusters hv hC₂ hC₂w (not_disjoint_iff.2 ⟨c, hcv, hcC₂⟩)
      exact ⟨fun h => disjoint_left.1 hdisj_uv h (hC₂v hdC₂),
        fun h => disjoint_left.1 hρuv h (hsub v hvG d (hC₂v hdC₂))⟩
  exact prop3_matches_of_cherry hH hσ hs4 huG hau hbu hcu hd.1 (hρ.mem u huG)
    (hsub u huG a hau) (hsub u huG b hbu) hρc hd.2

namespace GDLModel

variable (M : GDLModel X)

/-! ### Histories that fit the species tree -/

/-- The history `h` of a lineage entering the edge above `A` fits the species tree: every speciation
is at an internal node, and every lineage that stops at the end of an edge stops at a leaf. -/
private def prop3Fits : Finset X → History → Prop
  | _, .loss => True
  | A, .dup h₁ h₂ => prop3Fits A h₁ ∧ prop3Fits A h₂
  | A, .spec h₁ h₂ => 2 ≤ #A ∧ prop3Fits (M.left A) h₁ ∧ prop3Fits (M.right A) h₂
  | A, .leaf => #A = 1

/-- A history of positive probability fits the species tree: `edgeProb` vanishes for a speciation at
a leaf and for a lineage that stops at an internal node. -/
private theorem prop3_fits (h : History) :
    ∀ A t, M.edgeProb A t h ≠ 0 → prop3Fits M A h := by
  induction h with
  | loss => intro _ _ _; simp only [prop3Fits]
  | dup h₁ h₂ ih₁ ih₂ =>
    intro A t hne
    simp only [prop3Fits]
    refine ⟨?_, ?_⟩
    · by_contra hf
      apply hne
      have h0 : ∀ s, M.edgeProb A s h₁ = 0 := fun s => by
        by_contra hs
        exact hf (ih₁ A s hs)
      simp only [edgeProb, h0, zero_mul, mul_zero, intervalIntegral.integral_zero]
    · by_contra hf
      apply hne
      have h0 : ∀ s, M.edgeProb A s h₂ = 0 := fun s => by
        by_contra hs
        exact hf (ih₂ A s hs)
      simp only [edgeProb, h0, mul_zero, intervalIntegral.integral_zero]
  | spec h₁ h₂ ih₁ ih₂ =>
    intro A t hne
    simp only [edgeProb] at hne
    simp only [prop3Fits]
    split_ifs at hne with h2
    · obtain ⟨-, hne'⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.1 hne'
      exact ⟨h2, ih₁ _ _ hne₁, ih₂ _ _ hne₂⟩
    · exact absurd rfl hne
  | leaf =>
    intro A t hne
    simp only [edgeProb] at hne
    simp only [prop3Fits]
    split_ifs at hne with h1
    · exact h1
    · exact absurd rfl hne

/-- The left and right clusters of an internal node of the species tree are its two children. -/
private theorem prop3_species_children {A : Finset X} (hA : A ∈ M.σ.clusters) (h2 : 2 ≤ #A) :
    M.left A ∈ childClusters M.σ.clusters A ∧ M.right A ∈ childClusters M.σ.clusters A ∧
      M.left A ≠ M.right A := by
  have hσ : IsHierarchy M.σ.clusters :=
    ⟨M.σ.univ_mem, M.σ.singleton_mem, M.σ.nonempty_of_mem, M.σ.laminar⟩
  obtain ⟨B, hB, C, hC, hBC, hBCA⟩ := M.binary A hA h2
  have hch := hσ.childClusters_eq_pair hB hC hBC hBCA
  have hBC' : B ≠ C := fun h => by
    obtain ⟨x, hx⟩ := M.σ.nonempty_of_mem B hB
    exact disjoint_left.1 hBC hx (h ▸ hx)
  have hl : M.left A ∈ childClusters M.σ.clusters A := M.left_mem A hA h2
  rw [hch, mem_insert, mem_singleton] at hl
  rw [hch]
  rcases hl with hl | hl
  · have hr : M.right A = C := by
      rw [AstralProChallenge.GDLModel.right, hl, ← hBCA, union_sdiff_left,
        sdiff_eq_self_of_disjoint hBC.symm]
    rw [hl, hr]
    simp [hBC']
  · have hr : M.right A = B := by
      rw [AstralProChallenge.GDLModel.right, hl, ← hBCA, union_sdiff_right,
        sdiff_eq_self_of_disjoint hBC]
    rw [hl, hr]
    simp [hBC'.symm]

/-- The species of the genes of a history that fits the species tree below `A` are in `A`. -/
private theorem prop3_genes_mem (h : History) :
    ∀ A ∈ M.σ.clusters, prop3Fits M A h → ∀ x ∈ M.genes A h, x ∈ A := by
  induction h with
  | loss => intro A _ _ x hx; simp [genes] at hx
  | dup h₁ h₂ ih₁ ih₂ =>
    intro A hA hf x hx
    simp only [prop3Fits] at hf
    simp only [genes, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih₁ A hA hf.1 x hx
    · exact ih₂ A hA hf.2 x hx
  | spec h₁ h₂ ih₁ ih₂ =>
    intro A hA hf x hx
    simp only [prop3Fits] at hf
    obtain ⟨hl, hr, -⟩ := prop3_species_children M hA hf.1
    simp only [genes, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (mem_childClusters.1 hl).2.1.subset (ih₁ _ (mem_childClusters.1 hl).1 hf.2.1 x hx)
    · exact (mem_childClusters.1 hr).2.1.subset (ih₂ _ (mem_childClusters.1 hr).1 hf.2.2 x hx)
  | leaf =>
    intro A _ _ x hx
    simpa [genes] using hx

/-- The labels of the positions `o, …, o + n - 1` of the genes of a history that fits the species
tree below `A` are in `A`. -/
private theorem prop3_lab_mem {h : History} {A : Finset X} (hA : A ∈ M.σ.clusters)
    (hf : prop3Fits M A h) {o : ℕ} {lab : ℕ → X}
    (hlab : ∀ i (hi : i < (M.genes A h).length), lab (o + i) = (M.genes A h)[i]) :
    ∀ i, o ≤ i → i < o + (M.genes A h).length → lab i ∈ A := by
  intro i h1 h2
  have := hlab (i - o) (by omega)
  rw [show o + (i - o) = i by omega] at this
  rw [this]
  exact prop3_genes_mem M h A hA hf _ (List.getElem_mem _)

/-! ### The events of a history -/

/-- The positions `o, …, o + k - 1`, as `GDLModel.events` writes them, form an interval. -/
private theorem prop3_range_map (o k : ℕ) : (range k).map (addLeftEmbedding o) = Ico o (o + k) := by
  refine Finset.ext fun i => ?_
  simp only [Finset.mem_map, mem_range, addLeftEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨i - o, by omega, by omega⟩

/-- The node of the species tree where each event below a lineage entering the edge above `A`
happened, given the positions of its genes: the lower end `A` of the edge for a duplication on it,
the node `A` for a speciation at it. -/
private def prop3Loc : Finset X → ℕ → History → Finset ℕ → Finset X
  | A, o, .dup h₁ h₂, S =>
      if S ⊆ Ico o (o + (M.genes A h₁).length) then prop3Loc A o h₁ S
      else if S ⊆ Ico (o + (M.genes A h₁).length)
          (o + (M.genes A h₁).length + (M.genes A h₂).length) then
        prop3Loc A (o + (M.genes A h₁).length) h₂ S
      else A
  | A, o, .spec h₁ h₂, S =>
      if S ⊆ Ico o (o + (M.genes (M.left A) h₁).length) then prop3Loc (M.left A) o h₁ S
      else if S ⊆ Ico (o + (M.genes (M.left A) h₁).length)
          (o + (M.genes (M.left A) h₁).length + (M.genes (M.right A) h₂).length) then
        prop3Loc (M.right A) (o + (M.genes (M.left A) h₁).length) h₂ S
      else A
  | A, _, _, _ => A

/-- The positions `S` are those of one gene, or those of the genes below an event of `E`. -/
private def prop3Node (E : List (Finset ℕ × Bool × Finset ℕ)) (S : Finset ℕ) : Prop :=
  (∃ i, S = {i}) ∨ ∃ e ∈ E, e.1 = S

omit [Fintype X] [DecidableEq X] in
private theorem prop3Node_mono {E E' : List (Finset ℕ × Bool × Finset ℕ)}
    (h : ∀ e ∈ E, e ∈ E') {S : Finset ℕ} (hS : prop3Node E S) : prop3Node E' S := by
  rcases hS with hS | ⟨e, he, rfl⟩
  · exact Or.inl hS
  · exact Or.inr ⟨e, h e he, rfl⟩

/-- The events `E` below a lineage entering the edge above `A`, whose genes are at the positions
`o, …, o + n - 1` and have the species `lab`, form a tagged tree reconciled with the species tree by
`ℓ`. The positions of each event lie among these and are split by those of its left side into two
nonempty sides, each a gene or an event; the positions of all the genes are a gene or an event; the
events are nested or disjoint, with distinct positions. Each event happened at a node `ℓ` of the
species tree below `A`, above the species of its genes and below the nodes of the events above it;
the two sides of a speciation go down the two children of its node. -/
private structure Prop3Inv (E : List (Finset ℕ × Bool × Finset ℕ)) (o n : ℕ) (A : Finset X)
    (ℓ : Finset ℕ → Finset X) (lab : ℕ → X) : Prop where
  sub : ∀ e ∈ E, ∀ i ∈ e.1, o ≤ i ∧ i < o + n
  left_sub : ∀ e ∈ E, e.2.2 ⊆ e.1
  left_ne : ∀ e ∈ E, e.2.2.Nonempty
  right_ne : ∀ e ∈ E, (e.1 \ e.2.2).Nonempty
  node_left : ∀ e ∈ E, prop3Node E e.2.2
  node_right : ∀ e ∈ E, prop3Node E (e.1 \ e.2.2)
  node_top : 0 < n → prop3Node E (Ico o (o + n))
  laminar : ∀ e ∈ E, ∀ e' ∈ E, e.1 ⊆ e'.1 ∨ e'.1 ⊆ e.1 ∨ Disjoint e.1 e'.1
  unique : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e = e'
  loc_mem : ∀ e ∈ E, ℓ e.1 ∈ M.σ.clusters
  loc_sub : ∀ e ∈ E, ℓ e.1 ⊆ A
  lab_mem : ∀ e ∈ E, ∀ i ∈ e.1, lab i ∈ ℓ e.1
  loc_mono : ∀ e ∈ E, ∀ e' ∈ E, e.1 ⊆ e'.1 → ℓ e.1 ⊆ ℓ e'.1
  spec : ∀ e ∈ E, e.2.1 = true → 2 ≤ #(ℓ e.1) ∧
    (∀ i ∈ e.2.2, lab i ∈ M.left (ℓ e.1)) ∧ (∀ i ∈ e.1 \ e.2.2, lab i ∈ M.right (ℓ e.1)) ∧
    (∀ e' ∈ E, e'.1 ⊆ e.2.2 → ℓ e'.1 ⊆ M.left (ℓ e.1)) ∧
    (∀ e' ∈ E, e'.1 ⊆ e.1 \ e.2.2 → ℓ e'.1 ⊆ M.right (ℓ e.1))

/-- A history with no event: a loss (no gene) or a leaf (one gene). -/
private theorem prop3_inv_nil {o n : ℕ} {A : Finset X} {ℓ : Finset ℕ → Finset X} {lab : ℕ → X}
    (hn : 0 < n → n = 1) : Prop3Inv M [] o n A ℓ lab := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try (intro e he; simp at he)
  rw [hn h, Nat.Ico_succ_singleton]
  exact Or.inl ⟨o, rfl⟩

/-- **An event with two sides.** The events below a duplication (`t = false`, `A₁ = A₂ = A`) or a
speciation (`t = true`, `A₁`, `A₂` the children of `A`) with `n₁` and `n₂` surviving genes on its
two sides are the event itself, when both sides survive, then the events of the two sides; they
satisfy `Prop3Inv` when the events of each side do. -/
private theorem prop3_inv_node {A A₁ A₂ : Finset X} {t : Bool} {o n₁ n₂ : ℕ}
    {E₁ E₂ : List (Finset ℕ × Bool × Finset ℕ)} {ℓ ℓ₁ ℓ₂ : Finset ℕ → Finset X} {lab : ℕ → X}
    (hA : A ∈ M.σ.clusters) (hA₁ : A₁ ⊆ A) (hA₂ : A₂ ⊆ A)
    (ht : t = true → 2 ≤ #A ∧ A₁ = M.left A ∧ A₂ = M.right A)
    (hlab₁ : ∀ i, o ≤ i → i < o + n₁ → lab i ∈ A₁)
    (hlab₂ : ∀ i, o + n₁ ≤ i → i < o + n₁ + n₂ → lab i ∈ A₂)
    (hℓ : 0 < n₁ → 0 < n₂ → ℓ (Ico o (o + (n₁ + n₂))) = A)
    (hℓ₁ : ∀ S : Finset ℕ, (∀ i ∈ S, o ≤ i ∧ i < o + n₁) → ℓ S = ℓ₁ S)
    (hℓ₂ : ∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, o + n₁ ≤ i ∧ i < o + n₁ + n₂) → ℓ S = ℓ₂ S)
    (h₁ : Prop3Inv M E₁ o n₁ A₁ ℓ₁ lab) (h₂ : Prop3Inv M E₂ (o + n₁) n₂ A₂ ℓ₂ lab) :
    Prop3Inv M ((if 0 < n₁ ∧ 0 < n₂ then [(Ico o (o + (n₁ + n₂)), t, Ico o (o + n₁))] else []) ++
      E₁ ++ E₂) o (n₁ + n₂) A ℓ lab := by
  set hd : Finset ℕ × Bool × Finset ℕ := (Ico o (o + (n₁ + n₂)), t, Ico o (o + n₁))
  set E := (if 0 < n₁ ∧ 0 < n₂ then [hd] else []) ++ E₁ ++ E₂
  have hmem : ∀ e ∈ E, (0 < n₁ ∧ 0 < n₂ ∧ e = hd) ∨ e ∈ E₁ ∨ e ∈ E₂ := by
    intro e he
    simp only [E, List.mem_append] at he
    split_ifs at he with h
    · simp only [List.mem_singleton] at he
      rcases he with (he | he) | he
      · exact Or.inl ⟨h.1, h.2, he⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr he)
    · simp only [List.not_mem_nil, false_or] at he
      exact Or.inr he
  have hhdE : 0 < n₁ → 0 < n₂ → hd ∈ E := fun h1 h2 => by simp [E, h1, h2]
  have hE₁ : ∀ e ∈ E₁, e ∈ E := fun e he => by simp [E, he]
  have hE₂ : ∀ e ∈ E₂, e ∈ E := fun e he => by simp [E, he]
  have hb₁ : ∀ e ∈ E₁, ∀ i ∈ e.1, o ≤ i ∧ i < o + n₁ := h₁.sub
  have hb₂ : ∀ e ∈ E₂, ∀ i ∈ e.1, o + n₁ ≤ i ∧ i < o + n₁ + n₂ := h₂.sub
  have hne₁ : ∀ e ∈ E₁, e.1.Nonempty := fun e he => (h₁.left_ne e he).mono (h₁.left_sub e he)
  have hne₂ : ∀ e ∈ E₂, e.1.Nonempty := fun e he => (h₂.left_ne e he).mono (h₂.left_sub e he)
  have hhd1 : ∀ i, i ∈ hd.1 ↔ o ≤ i ∧ i < o + (n₁ + n₂) := fun i => mem_Ico
  have hhd2 : ∀ i, i ∈ hd.2.2 ↔ o ≤ i ∧ i < o + n₁ := fun i => mem_Ico
  have sub : ∀ e ∈ E, ∀ i ∈ e.1, o ≤ i ∧ i < o + (n₁ + n₂) := by
    intro e he i hi
    rcases hmem e he with ⟨-, -, rfl⟩ | he | he
    · exact (hhd1 i).1 hi
    · have := hb₁ e he i hi
      omega
    · have := hb₂ e he i hi
      omega
  have hin₁ : ∀ e ∈ E, (∀ i ∈ e.1, i < o + n₁) → e ∈ E₁ := by
    intro e he hlt
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · have := hlt (o + n₁) ((hhd1 _).2 (by omega))
      omega
    · exact he
    · obtain ⟨i, hi⟩ := hne₂ e he
      have := hlt i hi
      have := hb₂ e he i hi
      omega
  have hin₂ : ∀ e ∈ E, (∀ i ∈ e.1, o + n₁ ≤ i) → e ∈ E₂ := by
    intro e he hle
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · have := hle o ((hhd1 _).2 (by omega))
      omega
    · obtain ⟨i, hi⟩ := hne₁ e he
      have := hle i hi
      have := hb₁ e he i hi
      omega
    · exact he
  have hℓE₁ : ∀ e ∈ E₁, ℓ e.1 = ℓ₁ e.1 := fun e he => hℓ₁ _ (hb₁ e he)
  have hℓE₂ : ∀ e ∈ E₂, ℓ e.1 = ℓ₂ e.1 := fun e he => hℓ₂ _ (hne₂ e he) (hb₂ e he)
  have hlabA : ∀ i, o ≤ i → i < o + (n₁ + n₂) → lab i ∈ A := fun i h1 h2 => by
    by_cases h : i < o + n₁
    · exact hA₁ (hlab₁ i h1 h)
    · exact hA₂ (hlab₂ i (by omega) (by omega))
  have loc_sub : ∀ e ∈ E, ℓ e.1 ⊆ A := by
    intro e he
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · rw [hℓ h1 h2]
    · rw [hℓE₁ e he]
      exact (h₁.loc_sub e he).trans hA₁
    · rw [hℓE₂ e he]
      exact (h₂.loc_sub e he).trans hA₂
  have hsdiff : hd.1 \ hd.2.2 = Ico (o + n₁) (o + n₁ + n₂) := by
    refine Finset.ext fun i => ?_
    rw [Finset.mem_sdiff, hhd1, hhd2, mem_Ico]
    omega
  refine ⟨sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, loc_sub, ?_, ?_, ?_⟩
  · -- the left side is inside the event
    intro e he
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · exact Ico_subset_Ico le_rfl (by omega)
    · exact h₁.left_sub e he
    · exact h₂.left_sub e he
  · intro e he
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · exact ⟨o, (hhd2 o).2 (by omega)⟩
    · exact h₁.left_ne e he
    · exact h₂.left_ne e he
  · intro e he
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · rw [hsdiff]
      exact ⟨o + n₁, mem_Ico.2 (by omega)⟩
    · exact h₁.right_ne e he
    · exact h₂.right_ne e he
  · intro e he
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · exact prop3Node_mono hE₁ (h₁.node_top h1)
    · exact prop3Node_mono hE₁ (h₁.node_left e he)
    · exact prop3Node_mono hE₂ (h₂.node_left e he)
  · intro e he
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · rw [hsdiff]
      exact prop3Node_mono hE₂ (h₂.node_top h2)
    · exact prop3Node_mono hE₁ (h₁.node_right e he)
    · exact prop3Node_mono hE₂ (h₂.node_right e he)
  · -- the top of the subtree
    intro hn
    by_cases h1 : 0 < n₁
    · by_cases h2 : 0 < n₂
      · exact Or.inr ⟨hd, hhdE h1 h2, rfl⟩
      · have : Ico o (o + (n₁ + n₂)) = Ico o (o + n₁) := by
          rw [show n₂ = 0 by omega, add_zero]
        rw [this]
        exact prop3Node_mono hE₁ (h₁.node_top h1)
    · have : Ico o (o + (n₁ + n₂)) = Ico (o + n₁) (o + n₁ + n₂) := by
        rw [show n₁ = 0 by omega]
        simp
      rw [this]
      exact prop3Node_mono hE₂ (h₂.node_top (by omega))
  · -- nested or disjoint
    have hsubhd : ∀ e ∈ E, e.1 ⊆ hd.1 := fun e he i hi => (hhd1 i).2 (sub e he i hi)
    intro e he e' he'
    rcases hmem e he with ⟨-, -, rfl⟩ | he₁ | he₂
    · exact Or.inr (Or.inl (hsubhd e' he'))
    · rcases hmem e' he' with ⟨-, -, rfl⟩ | he₁' | he₂'
      · exact Or.inl (hsubhd e he)
      · exact h₁.laminar e he₁ e' he₁'
      · refine Or.inr (Or.inr (disjoint_left.2 fun i hi hi' => ?_))
        have := hb₁ e he₁ i hi
        have := hb₂ e' he₂' i hi'
        omega
    · rcases hmem e' he' with ⟨-, -, rfl⟩ | he₁' | he₂'
      · exact Or.inl (hsubhd e he)
      · refine Or.inr (Or.inr (disjoint_left.2 fun i hi hi' => ?_))
        have := hb₂ e he₂ i hi
        have := hb₁ e' he₁' i hi'
        omega
      · exact h₂.laminar e he₂ e' he₂'
  · -- distinct events have distinct clusters
    intro e he e' he' heq
    rcases hmem e' he' with ⟨-, -, rfl⟩ | he₁' | he₂'
    · rcases hmem e he with ⟨-, -, rfl⟩ | he₁ | he₂
      · rfl
      · have : hd ∈ E₁ := hin₁ hd he' fun i hi => (hb₁ e he₁ i (heq ▸ hi)).2
        exact h₁.unique e he₁ hd this heq
      · have : hd ∈ E₂ := hin₂ hd he' fun i hi => (hb₂ e he₂ i (heq ▸ hi)).1
        exact h₂.unique e he₂ hd this heq
    · have : e ∈ E₁ := hin₁ e he fun i hi => (hb₁ e' he₁' i (heq ▸ hi)).2
      exact h₁.unique e this e' he₁' heq
    · have : e ∈ E₂ := hin₂ e he fun i hi => (hb₂ e' he₂' i (heq ▸ hi)).1
      exact h₂.unique e this e' he₂' heq
  · intro e he
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · rw [hℓ h1 h2]
      exact hA
    · rw [hℓE₁ e he]
      exact h₁.loc_mem e he
    · rw [hℓE₂ e he]
      exact h₂.loc_mem e he
  · intro e he i hi
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · rw [hℓ h1 h2]
      obtain ⟨hi1, hi2⟩ := (hhd1 i).1 hi
      exact hlabA i hi1 hi2
    · rw [hℓE₁ e he]
      exact h₁.lab_mem e he i hi
    · rw [hℓE₂ e he]
      exact h₂.lab_mem e he i hi
  · intro e he e' he' hsub
    rcases hmem e' he' with ⟨h1, h2, rfl⟩ | he' | he'
    · rw [hℓ h1 h2]
      exact loc_sub e he
    · have he₁ : e ∈ E₁ := hin₁ e he fun i hi => (hb₁ e' he' i (hsub hi)).2
      rw [hℓE₁ e he₁, hℓE₁ e' he']
      exact h₁.loc_mono e he₁ e' he' hsub
    · have he₂ : e ∈ E₂ := hin₂ e he fun i hi => (hb₂ e' he' i (hsub hi)).1
      rw [hℓE₂ e he₂, hℓE₂ e' he']
      exact h₂.loc_mono e he₂ e' he' hsub
  · intro e he htag
    rcases hmem e he with ⟨h1, h2, rfl⟩ | he | he
    · obtain ⟨h2A, hl, hr⟩ := ht htag
      rw [hℓ h1 h2]
      refine ⟨h2A, fun i hi => ?_, fun i hi => ?_, fun e' he' hsub => ?_, fun e' he' hsub => ?_⟩
      · rw [← hl]
        obtain ⟨hi1, hi2⟩ := (hhd2 i).1 hi
        exact hlab₁ i hi1 hi2
      · rw [← hr]
        rw [hsdiff, mem_Ico] at hi
        exact hlab₂ i hi.1 hi.2
      · have he'₁ : e' ∈ E₁ := hin₁ e' he' fun i hi => ((hhd2 i).1 (hsub hi)).2
        rw [hℓE₁ e' he'₁, ← hl]
        exact h₁.loc_sub e' he'₁
      · have he'₂ : e' ∈ E₂ := hin₂ e' he' fun i hi => by
          have := hsub hi
          rw [hsdiff, mem_Ico] at this
          exact this.1
        rw [hℓE₂ e' he'₂, ← hr]
        exact h₂.loc_sub e' he'₂
    · obtain ⟨h2A, hl, hr, hsl, hsr⟩ := h₁.spec e he htag
      rw [hℓE₁ e he]
      refine ⟨h2A, hl, hr, fun e' he' hsub => ?_, fun e' he' hsub => ?_⟩
      · have he'₁ : e' ∈ E₁ :=
          hin₁ e' he' fun i hi => (hb₁ e he i (h₁.left_sub e he (hsub hi))).2
        rw [hℓE₁ e' he'₁]
        exact hsl e' he'₁ hsub
      · have he'₁ : e' ∈ E₁ :=
          hin₁ e' he' fun i hi => (hb₁ e he i (Finset.mem_sdiff.1 (hsub hi)).1).2
        rw [hℓE₁ e' he'₁]
        exact hsr e' he'₁ hsub
    · obtain ⟨h2A, hl, hr, hsl, hsr⟩ := h₂.spec e he htag
      rw [hℓE₂ e he]
      refine ⟨h2A, hl, hr, fun e' he' hsub => ?_, fun e' he' hsub => ?_⟩
      · have he'₂ : e' ∈ E₂ :=
          hin₂ e' he' fun i hi => (hb₂ e he i (h₂.left_sub e he (hsub hi))).1
        rw [hℓE₂ e' he'₂]
        exact hsl e' he'₂ hsub
      · have he'₂ : e' ∈ E₂ :=
          hin₂ e' he' fun i hi => (hb₂ e he i (Finset.mem_sdiff.1 (hsub hi)).1).1
        rw [hℓE₂ e' he'₂]
        exact hsr e' he'₂ hsub

omit [Fintype X] [DecidableEq X] in
/-- The node of the species tree of the events below an event whose sides have the positions
`o, …, o + n₁ - 1` and `o + n₁, …, o + n₁ + n₂ - 1`: that of the left side for positions in the
first, that of the right side for positions in the second, and `A` for the event itself. -/
private theorem prop3_ite_loc {ℓ ℓ₁ ℓ₂ : Finset ℕ → Finset X} {A : Finset X} {o n₁ n₂ : ℕ}
    (hℓ : ∀ S, ℓ S = if S ⊆ Ico o (o + n₁) then ℓ₁ S
      else if S ⊆ Ico (o + n₁) (o + n₁ + n₂) then ℓ₂ S else A) :
    (0 < n₁ → 0 < n₂ → ℓ (Ico o (o + (n₁ + n₂))) = A) ∧
    (∀ S : Finset ℕ, (∀ i ∈ S, o ≤ i ∧ i < o + n₁) → ℓ S = ℓ₁ S) ∧
    (∀ S : Finset ℕ, S.Nonempty → (∀ i ∈ S, o + n₁ ≤ i ∧ i < o + n₁ + n₂) → ℓ S = ℓ₂ S) := by
  refine ⟨fun h1 h2 => ?_, fun S hS => ?_, fun S hne hS => ?_⟩
  · rw [hℓ, ite_eq_right, ite_eq_right]
    · intro h
      have := mem_Ico.1 (h (mem_Ico.2 (by omega : o ≤ o ∧ o < o + (n₁ + n₂))))
      omega
    · intro h
      have := mem_Ico.1 (h (mem_Ico.2 (by omega : o ≤ o + n₁ ∧ o + n₁ < o + (n₁ + n₂))))
      omega
  · rw [hℓ, ite_eq_left (show S ⊆ Ico o (o + n₁) from fun i hi => mem_Ico.2 (hS i hi))]
  · obtain ⟨j, hj⟩ := hne
    rw [hℓ, ite_eq_right, ite_eq_left
      (show S ⊆ Ico (o + n₁) (o + n₁ + n₂) from fun i hi => mem_Ico.2 (hS i hi))]
    intro h
    have := mem_Ico.1 (h hj)
    have := hS j hj
    omega

/-- **The events of a history that fits the species tree** form a tagged tree reconciled with it
(`Prop3Inv`), by induction on the history. -/
private theorem prop3_inv (h : History) :
    ∀ (A : Finset X) (o : ℕ) (lab : ℕ → X), A ∈ M.σ.clusters → prop3Fits M A h →
      (∀ i (hi : i < (M.genes A h).length), lab (o + i) = (M.genes A h)[i]) →
      Prop3Inv M (M.events A o h) o (M.genes A h).length A (prop3Loc M A o h) lab := by
  induction h with
  | loss =>
    intro A o lab _ _ _
    simp only [events, genes, List.length_nil]
    exact prop3_inv_nil M (by omega)
  | leaf =>
    intro A o lab _ hf _
    simp only [prop3Fits] at hf
    simp only [events, genes, length_toList, hf]
    exact prop3_inv_nil M fun _ => rfl
  | dup h₁ h₂ ih₁ ih₂ =>
    intro A o lab hA hf hlab
    simp only [prop3Fits] at hf
    set n₁ := (M.genes A h₁).length
    set n₂ := (M.genes A h₂).length
    have hlen : (M.genes A (.dup h₁ h₂)).length = n₁ + n₂ := by simp [genes, n₁, n₂]
    have hlab₁ : ∀ i (hi : i < n₁), lab (o + i) = (M.genes A h₁)[i] := fun i hi => by
      rw [hlab i (by omega)]
      simp only [genes]
      rw [List.getElem_append_left hi]
    have hlab₂ : ∀ i (hi : i < n₂), lab (o + n₁ + i) = (M.genes A h₂)[i] := fun i hi => by
      rw [show o + n₁ + i = o + (n₁ + i) by omega, hlab (n₁ + i) (by omega)]
      simp only [genes]
      rw [List.getElem_append_right (by omega)]
      simp [n₁]
    have hev : M.events A o (.dup h₁ h₂) =
        (if 0 < n₁ ∧ 0 < n₂ then [(Ico o (o + (n₁ + n₂)), false, Ico o (o + n₁))] else []) ++
          M.events A o h₁ ++ M.events A (o + n₁) h₂ := by
      simp only [events, prop3_range_map]
      rfl
    obtain ⟨hℓ, hℓ₁, hℓ₂⟩ := prop3_ite_loc (ℓ := prop3Loc M A o (.dup h₁ h₂))
      (ℓ₁ := prop3Loc M A o h₁) (ℓ₂ := prop3Loc M A (o + n₁) h₂) (A := A) (o := o) (n₁ := n₁)
      (n₂ := n₂) (fun S => by simp only [prop3Loc, n₁, n₂])
    rw [hev, hlen]
    exact prop3_inv_node M hA subset_rfl subset_rfl (by simp)
      (prop3_lab_mem M hA hf.1 hlab₁) (prop3_lab_mem M hA hf.2 hlab₂) hℓ hℓ₁ hℓ₂
      (ih₁ A o lab hA hf.1 hlab₁) (ih₂ A (o + n₁) lab hA hf.2 hlab₂)
  | spec h₁ h₂ ih₁ ih₂ =>
    intro A o lab hA hf hlab
    simp only [prop3Fits] at hf
    obtain ⟨hl, hr, -⟩ := prop3_species_children M hA hf.1
    have hlσ := (mem_childClusters.1 hl).1
    have hrσ := (mem_childClusters.1 hr).1
    set n₁ := (M.genes (M.left A) h₁).length
    set n₂ := (M.genes (M.right A) h₂).length
    have hlen : (M.genes A (.spec h₁ h₂)).length = n₁ + n₂ := by simp [genes, n₁, n₂]
    have hlab₁ : ∀ i (hi : i < n₁), lab (o + i) = (M.genes (M.left A) h₁)[i] := fun i hi => by
      rw [hlab i (by omega)]
      simp only [genes]
      rw [List.getElem_append_left hi]
    have hlab₂ : ∀ i (hi : i < n₂), lab (o + n₁ + i) = (M.genes (M.right A) h₂)[i] :=
      fun i hi => by
        rw [show o + n₁ + i = o + (n₁ + i) by omega, hlab (n₁ + i) (by omega)]
        simp only [genes]
        rw [List.getElem_append_right (by omega)]
        simp [n₁]
    have hev : M.events A o (.spec h₁ h₂) =
        (if 0 < n₁ ∧ 0 < n₂ then [(Ico o (o + (n₁ + n₂)), true, Ico o (o + n₁))] else []) ++
          M.events (M.left A) o h₁ ++ M.events (M.right A) (o + n₁) h₂ := by
      simp only [events, prop3_range_map]
      rfl
    obtain ⟨hℓ, hℓ₁, hℓ₂⟩ := prop3_ite_loc (ℓ := prop3Loc M A o (.spec h₁ h₂))
      (ℓ₁ := prop3Loc M (M.left A) o h₁) (ℓ₂ := prop3Loc M (M.right A) (o + n₁) h₂) (A := A)
      (o := o) (n₁ := n₁) (n₂ := n₂) (fun S => by simp only [prop3Loc, n₁, n₂])
    rw [hev, hlen]
    exact prop3_inv_node M hA (mem_childClusters.1 hl).2.1.subset
      (mem_childClusters.1 hr).2.1.subset (fun _ => ⟨hf.1, rfl, rfl⟩)
      (prop3_lab_mem M hlσ hf.2.1 hlab₁) (prop3_lab_mem M hrσ hf.2.2 hlab₂) hℓ hℓ₁ hℓ₂
      (ih₁ (M.left A) o lab hlσ hf.2.1 hlab₁) (ih₂ (M.right A) (o + n₁) lab hrσ hf.2.2 hlab₂)

/-! ### The observed gene tree -/

/-- **A tree built from its events.** A gene tree whose clusters are the genes, the positions of the
genes below each event of `E`, and the root, and whose left children and tags are read from `E`,
is a tagged tree reconciled with the species tree when the events satisfy `Prop3Inv`: each node
goes to the node `ℓ` of its event, each gene to its species. -/
private theorem prop3_tree {G : GeneTree X} {E : List (Finset ℕ × Bool × Finset ℕ)}
    {ℓ : Finset ℕ → Finset X} {lab : ℕ → X} (hm : 0 < G.m)
    (hcl : G.clusters = insert univ ((univ.image fun i => {i}) ∪
      (E.map fun e => toFin G.m e.1).toFinset))
    (hleft : ∀ U e, E.find? (fun e => decide (toFin G.m e.1 = U)) = some e →
      G.left U = toFin G.m e.2.2)
    (hspec : ∀ U, G.spec U = E.any fun e => decide (toFin G.m e.1 = U) && e.2.1)
    (hlabel : ∀ i : Fin G.m, G.label i = lab i) (I : Prop3Inv M E 0 G.m univ ℓ lab) :
    G.IsTagged ∧ ∃ ρ, G.IsReconciled M.σ.clusters ρ := by
  -- positions and genes
  have hbd : ∀ e ∈ E, ∀ i ∈ e.1, i < G.m := fun e he i hi => by
    have := I.sub e he i hi
    omega
  have memT : ∀ (S : Finset ℕ) (i : Fin G.m), i ∈ toFin G.m S ↔ (i : ℕ) ∈ S := fun S i => by
    simp [toFin]
  have toFin_sub : ∀ {S S' : Finset ℕ}, S ⊆ S' → toFin G.m S ⊆ toFin G.m S' :=
    fun h i hi => (memT _ _).2 (h ((memT _ _).1 hi))
  have sub_toFin : ∀ {S S' : Finset ℕ}, (∀ i ∈ S, i < G.m) → toFin G.m S ⊆ toFin G.m S' →
      S ⊆ S' := fun hS h i hi => (memT _ ⟨i, hS i hi⟩).1 (h ((memT _ ⟨i, hS i hi⟩).2 hi))
  have toFin_inj : ∀ {S S' : Finset ℕ}, (∀ i ∈ S, i < G.m) → (∀ i ∈ S', i < G.m) →
      toFin G.m S = toFin G.m S' → S = S' := fun hS hS' h =>
    Subset.antisymm (sub_toFin hS h.le) (sub_toFin hS' h.ge)
  have toFin_disj : ∀ {S S' : Finset ℕ}, Disjoint S S' → Disjoint (toFin G.m S) (toFin G.m S') :=
    fun h => disjoint_left.2 fun i hi hi' =>
      disjoint_left.1 h ((memT _ _).1 hi) ((memT _ _).1 hi')
  have toFin_sdiff : ∀ S S' : Finset ℕ, toFin G.m (S \ S') = toFin G.m S \ toFin G.m S' :=
    fun S S' => Finset.ext fun i => by simp only [Finset.mem_sdiff, memT]
  have map_toFin : ∀ S : Finset ℕ, (∀ i ∈ S, i < G.m) →
      (toFin G.m S).map Fin.valEmbedding = S := fun S hS => Finset.ext fun i => by
    simp only [Finset.mem_map, Fin.valEmbedding_apply, memT]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      exact ⟨⟨i, hS i hi⟩, hi, rfl⟩
  have card_toFin : ∀ S : Finset ℕ, (∀ i ∈ S, i < G.m) → #(toFin G.m S) = #S := fun S hS => by
    rw [← card_map Fin.valEmbedding, map_toFin S hS]
  have toFin_single : ∀ i (hi : i < G.m), toFin G.m {i} = {⟨i, hi⟩} := fun i hi =>
    Finset.ext fun j => by
      rw [memT, mem_singleton, mem_singleton, Fin.ext_iff]
  -- the clusters
  have mem_cl : ∀ U, U ∈ G.clusters ↔
      U = univ ∨ (∃ i, U = {i}) ∨ ∃ e ∈ E, toFin G.m e.1 = U := fun U => by
    rw [hcl, mem_insert, mem_union, mem_image, List.mem_toFinset, List.mem_map]
    simp only [mem_univ, true_and]
    constructor
    · rintro (h | ⟨i, rfl⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr h)
    · rintro (h | ⟨i, rfl⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr h)
  have ev_cl : ∀ e ∈ E, toFin G.m e.1 ∈ G.clusters := fun e he =>
    (mem_cl _).2 (Or.inr (Or.inr ⟨e, he, rfl⟩))
  have node_cl : ∀ S, prop3Node E S → (∀ i ∈ S, i < G.m) → toFin G.m S ∈ G.clusters := by
    rintro S (⟨i, rfl⟩ | ⟨e, he, rfl⟩) hS
    · rw [toFin_single i (hS i (mem_singleton_self i))]
      exact (mem_cl _).2 (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact ev_cl e he
  have ev_ne : ∀ e ∈ E, e.1.Nonempty := fun e he => (I.left_ne e he).mono (I.left_sub e he)
  have ev_two : ∀ e ∈ E, 2 ≤ #(toFin G.m e.1) := fun e he => by
    rw [card_toFin _ (hbd e he)]
    obtain ⟨i, hi⟩ := I.left_ne e he
    obtain ⟨j, hj⟩ := I.right_ne e he
    have hij : i ≠ j := fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ hi)
    exact one_lt_card.2 ⟨i, I.left_sub e he hi, j, (Finset.mem_sdiff.1 hj).1, hij⟩
  have big : ∀ U ∈ G.clusters, 2 ≤ #U → ∃ e ∈ E, toFin G.m e.1 = U := by
    intro U hU h2
    rcases (mem_cl U).1 hU with rfl | ⟨i, rfl⟩ | h
    · rcases I.node_top hm with ⟨i, hi⟩ | ⟨e, he, he'⟩
      · have := congrArg card hi
        rw [zero_add, Nat.card_Ico, card_singleton] at this
        rw [card_univ, Fintype.card_fin] at h2
        omega
      · refine ⟨e, he, eq_univ_of_forall fun i => (memT _ _).2 ?_⟩
        rw [he', mem_Ico]
        omega
    · rw [card_singleton] at h2
      omega
    · exact h
  have hne_cl : ∀ U ∈ G.clusters, U.Nonempty := by
    intro U hU
    rcases (mem_cl U).1 hU with rfl | ⟨i, rfl⟩ | ⟨e, he, rfl⟩
    · exact univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩
    · exact singleton_nonempty i
    · exact card_pos.1 (by have := ev_two e he; omega)
  have small : ∀ U ∈ G.clusters, ¬ 2 ≤ #U → ∃ i, U = {i} := fun U hU h2 =>
    card_eq_one.1 (by have := card_pos.2 (hne_cl U hU); omega)
  -- the left children and the tags
  have hleft_ev : ∀ e ∈ E, G.left (toFin G.m e.1) = toFin G.m e.2.2 := by
    intro e he
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1
      ((List.find?_isSome (p := fun e' => decide (toFin G.m e'.1 = toFin G.m e.1))).2
        ⟨e, he, decide_eq_true rfl⟩)
    have hp := List.find?_some he'
    have hp' : toFin G.m e'.1 = toFin G.m e.1 := of_decide_eq_true hp
    have hm' := List.mem_of_find?_eq_some he'
    have : e' = e := I.unique e' hm' e he (toFin_inj (hbd e' hm') (hbd e he) hp')
    rw [hleft _ e' he', this]
  have hspec_ev : ∀ U, G.spec U = true → ∃ e ∈ E, toFin G.m e.1 = U ∧ e.2.1 = true := by
    intro U hU
    rw [hspec, List.any_eq_true] at hU
    obtain ⟨e, he, h⟩ := hU
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e, he, h⟩
  -- the clusters form a hierarchy, and each event is split by its two sides
  have hH : IsHierarchy G.clusters := by
    refine ⟨(mem_cl _).2 (Or.inl rfl), fun i => (mem_cl _).2 (Or.inr (Or.inl ⟨i, rfl⟩)),
      hne_cl, fun U hU V hV => ?_⟩
    rcases (mem_cl U).1 hU with rfl | ⟨i, rfl⟩ | ⟨e, he, rfl⟩
    · exact Or.inr (Or.inl (subset_univ V))
    · by_cases hi : i ∈ V
      · exact Or.inl (singleton_subset_iff.2 hi)
      · exact Or.inr (Or.inr (disjoint_singleton_left.2 hi))
    · rcases (mem_cl V).1 hV with rfl | ⟨j, rfl⟩ | ⟨e', he', rfl⟩
      · exact Or.inl (subset_univ _)
      · by_cases hj : j ∈ toFin G.m e.1
        · exact Or.inr (Or.inl (singleton_subset_iff.2 hj))
        · exact Or.inr (Or.inr (disjoint_singleton_right.2 hj))
      · rcases I.laminar e he e' he' with h | h | h
        · exact Or.inl (toFin_sub h)
        · exact Or.inr (Or.inl (toFin_sub h))
        · exact Or.inr (Or.inr (toFin_disj h))
  have hsides : ∀ e ∈ E, toFin G.m e.2.2 ∈ G.clusters ∧ toFin G.m (e.1 \ e.2.2) ∈ G.clusters ∧
      Disjoint (toFin G.m e.2.2) (toFin G.m (e.1 \ e.2.2)) ∧
      toFin G.m e.2.2 ∪ toFin G.m (e.1 \ e.2.2) = toFin G.m e.1 := by
    intro e he
    refine ⟨node_cl _ (I.node_left e he) fun i hi => hbd e he i (I.left_sub e he hi),
      node_cl _ (I.node_right e he) fun i hi => hbd e he i (Finset.mem_sdiff.1 hi).1,
      toFin_disj disjoint_sdiff, ?_⟩
    rw [toFin_sdiff, union_sdiff_of_subset (toFin_sub (I.left_sub e he))]
  have hch : ∀ e ∈ E, childClusters G.clusters (toFin G.m e.1) =
      {toFin G.m e.2.2, toFin G.m (e.1 \ e.2.2)} := fun e he => by
    obtain ⟨h1, h2, h3, h4⟩ := hsides e he
    exact hH.childClusters_eq_pair h1 h2 h3 h4
  have hright_ev : ∀ e ∈ E, G.right (toFin G.m e.1) = toFin G.m (e.1 \ e.2.2) := fun e he => by
    rw [GeneTree.right, hleft_ev e he, toFin_sdiff]
  -- the species of the genes below a set of positions
  have hspecies : ∀ (S : Finset ℕ) (B : Finset X), (∀ i ∈ S, lab i ∈ B) →
      G.species (toFin G.m S) ⊆ B := fun S B h x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [hlabel]
    exact h i ((memT _ _).1 hi)
  -- the tagged tree
  have hT : G.IsTagged := by
    refine ⟨⟨hH, fun U hU h2 => ?_⟩, fun U hU h2 => ?_, fun U hU h2 hs => ?_⟩
    · obtain ⟨e, he, rfl⟩ := big U hU h2
      obtain ⟨h1, h2, h3, h4⟩ := hsides e he
      exact ⟨_, h1, _, h2, h3, h4⟩
    · obtain ⟨e, he, rfl⟩ := big U hU h2
      rw [hleft_ev e he, hch e he]
      exact mem_insert_self _ _
    · obtain ⟨e, he, rfl, ht⟩ := hspec_ev U hs
      obtain ⟨-, hl, hr, -, -⟩ := I.spec e he ht
      rw [hleft_ev e he, hright_ev e he]
      exact disjoint_of_subset_left (hspecies _ _ hl) (disjoint_of_subset_right (hspecies _ _ hr)
        disjoint_sdiff)
  -- the reconciliation: the node of its event, or the species of a gene
  let ρ : Finset (Fin G.m) → Finset X := fun U =>
    if 2 ≤ #U then ℓ (U.map Fin.valEmbedding) else G.species U
  have hρev : ∀ e ∈ E, ρ (toFin G.m e.1) = ℓ e.1 := fun e he => by
    simp only [ρ, ev_two e he, ↓reduceIte, map_toFin _ (hbd e he)]
  have hρsing : ∀ i : Fin G.m, ρ {i} = {lab i} := fun i => by
    simp only [ρ, card_singleton, GeneTree.species, image_singleton, hlabel]
    rfl
  -- the node of a side of an event
  have hside : ∀ e ∈ E, ∀ (S : Finset ℕ) (B : Finset X), S ⊆ e.1 → prop3Node E S →
      (∀ i ∈ S, lab i ∈ B) → (∀ e' ∈ E, e'.1 ⊆ S → ℓ e'.1 ⊆ B) → ρ (toFin G.m S) ⊆ B := by
    intro e he S B hSe hS hlabB hlocB
    have hSm : ∀ i ∈ S, i < G.m := fun i hi => hbd e he i (hSe hi)
    rcases hS with ⟨i, rfl⟩ | ⟨e', he', rfl⟩
    · rw [toFin_single i (hSm i (mem_singleton_self i)), hρsing]
      exact singleton_subset_iff.2 (hlabB i (mem_singleton_self i))
    · rw [hρev e' he']
      exact hlocB e' he' subset_rfl
  refine ⟨hT, ρ, ⟨fun U hU => ?_, fun i => ?_, fun U hU V hV hUV => ?_, fun U hU hs => ?_⟩⟩
  · by_cases h2 : 2 ≤ #U
    · obtain ⟨e, he, rfl⟩ := big U hU h2
      rw [hρev e he]
      exact I.loc_mem e he
    · obtain ⟨i, rfl⟩ := small U hU h2
      rw [hρsing]
      exact M.σ.singleton_mem _
  · rw [hρsing, hlabel]
  · by_cases h2 : 2 ≤ #U
    · obtain ⟨e, he, rfl⟩ := big U hU h2
      obtain ⟨e', he', rfl⟩ := big V hV (h2.trans (card_le_card hUV))
      rw [hρev e he, hρev e' he']
      exact I.loc_mono e he e' he' (sub_toFin (hbd e he) hUV)
    · obtain ⟨i, rfl⟩ := small U hU h2
      rw [hρsing]
      by_cases h2' : 2 ≤ #V
      · obtain ⟨e', he', rfl⟩ := big V hV h2'
        rw [hρev e' he']
        exact singleton_subset_iff.2
          (I.lab_mem e' he' i ((memT _ _).1 (hUV (mem_singleton_self i))))
      · obtain ⟨j, rfl⟩ := small V hV h2'
        rw [subset_singleton_iff] at hUV
        rcases hUV with h | h
        · exact absurd h (singleton_nonempty i).ne_empty
        · obtain rfl := singleton_inj.1 h
          rw [hρsing]
  · obtain ⟨hUc, h2⟩ := mem_filter.1 hU
    obtain ⟨e, he, rfl, ht⟩ := hspec_ev U hs
    obtain ⟨-, -, hne⟩ := (M.prop3_species_children (I.loc_mem e he) (I.spec e he ht).1)
    obtain ⟨h2A, hl, hr, hsl, hsr⟩ := I.spec e he ht
    obtain ⟨hlc, hrc, -⟩ := M.prop3_species_children (I.loc_mem e he) h2A
    rw [hρev e he]
    refine ⟨M.left (ℓ e.1), hlc, M.right (ℓ e.1), hrc, hne, ?_, ?_⟩
    · rw [hleft_ev e he]
      exact hside e he _ _ (I.left_sub e he) (I.node_left e he) hl hsl
    · rw [hright_ev e he]
      exact hside e he _ _ sdiff_subset (I.node_right e he) hr hsr

/-- **The support of the model** (`prop3:support`). The observed gene tree of a history of positive
probability is a tagged tree, correctly rooted and tagged, reconciled with the species tree.

Its internal nodes are the events of the history with surviving genes on both sides, each at the
interval of the positions of its genes. The reconciliation sends an event to the node of the species
tree where it happened, the lower end of its edge for a duplication and its node for a speciation,
and a gene to its species. A history of positive probability has its speciations at internal nodes
and its genes at leaves. -/
theorem observed_isReconciled {h : History} (hh : M.law h ≠ 0) (hs : M.Survives h) :
    (M.obs h).IsTagged ∧ ∃ ρ, (M.obs h).IsReconciled M.σ.clusters ρ := by
  have hf : prop3Fits M univ h := prop3_fits M h univ M.top hh
  have hne : M.genes univ h ≠ [] := hs
  obtain ⟨x₀, -⟩ := List.exists_mem_of_ne_nil _ hne
  let lab : ℕ → X := fun i => (M.genes univ h).getD i x₀
  have hlab : ∀ i (hi : i < (M.genes univ h).length), lab (0 + i) = (M.genes univ h)[i] :=
    fun i hi => by simp [lab, List.getD_eq_getElem?_getD, hi]
  have hleft : ∀ U e, (M.events univ 0 h).find? (fun e => decide (toFin (M.obs h).m e.1 = U)) =
      some e → (M.obs h).left U = toFin (M.obs h).m e.2.2 := by
    intro U e he
    simp only [GDLModel.obs, AstralProChallenge.GDLModel.observed]
    split
    · next e' he' =>
      exact congrArg (fun e => toFin (M.genes univ h).length e.2.2)
        (Option.some.inj (he'.symm.trans he))
    · next he' => exact absurd (he'.symm.trans he) (by simp)
  exact prop3_tree M (G := M.obs h) (List.length_pos_of_ne_nil hne) rfl hleft
    (fun U => rfl) (fun i => by
      simp only [lab, GDLModel.obs, AstralProChallenge.GDLModel.observed,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (show (i : ℕ) < (M.genes univ h).length from i.2),
        Option.getD_some]
      rfl)
    (prop3_inv M h univ 0 lab M.σ.univ_mem hf hlab)

/-- **Proposition 3** (`prop3`). Under the GDL model, every SQ of every correctly tagged and rooted
gene tree has the topology of the species tree. A history of positive conditional probability
survives and has positive probability, so its observed tree is reconciled with the species tree
(`observed_isReconciled`), and `prop3_of_isReconciled` applies. -/
theorem prop3 {h : History} (hh : M.condLaw h ≠ 0) :
    (M.obs h).IsTagged ∧
      ∀ Q ∈ (M.obs h).sqs, (M.obs h).Matches (unroot M.σ.clusters) Q := by
  have hs : M.Survives h := by
    by_contra hs
    exact hh (by simp [AstralProChallenge.GDLModel.condLaw, hs])
  have hl : M.law h ≠ 0 := fun hl =>
    hh (by simp [AstralProChallenge.GDLModel.condLaw, hs, hl])
  obtain ⟨hG, ρ, hρ⟩ := M.observed_isReconciled hl hs
  have hσ : IsHierarchy M.σ.clusters :=
    ⟨M.σ.univ_mem, M.σ.singleton_mem, M.σ.nonempty_of_mem, M.σ.laminar⟩
  exact ⟨hG, fun Q hQ => prop3_of_isReconciled hG hσ hρ (mem_filter.1 hQ).2⟩

/-- **The species tree maximizes the per-locus score** (`sc:max`). On every observed gene tree, the
unrooted species tree scores at least as much as every tree: every equivalence class of SQs matches
it (`prop3`), so its score is the number of all the classes. -/
theorem plScore_le {h : History} (hh : M.condLaw h ≠ 0) (T : Finset (Finset X)) :
    (M.obs h).plScore T ≤ (M.obs h).plScore (unroot M.σ.clusters) := by
  unfold GeneTree.plScore
  rw [filter_true_of_mem (M.prop3 hh).2]
  exact card_le_card (image_subset_image (filter_subset _ _))

end GDLModel

/-- The species tree on two species, a cherry with edges of length `1`. -/
private def prop3Cherry : AstralProChallenge.SpeciesTree (Fin 2) where
  clusters := {univ, {0}, {1}}
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length _ := 1
  length_pos _ _ _ := one_pos

/-- The GDL model on the cherry, with an edge of length `1` above the root and rates `1`. -/
private def prop3CherryModel : GDLModel (Fin 2) where
  σ := prop3Cherry
  binary := by
    unfold AstralProChallenge.SpeciesTree.IsBinary
    decide
  left _ := {0}
  left_mem := by
    unfold AstralProChallenge.childClusters
    decide
  top := 1
  top_nonneg := zero_le_one
  dupRate := 1
  lossRate := 1
  dupRate_nonneg := zero_le_one
  lossRate_nonneg := zero_le_one

/-- **Tagging can fail** (`disc:tags`, Discussion: "The algorithm we use is not guaranteed to find the
correct tags or the root under complex scenarios involving gene duplication and subsequent losses").
A gene family of positive probability whose correct tag at a node differs from the tag that
Algorithm 1 gives it: on two species `0, 1`, a duplication on the edge above the root; after the
speciation at the root, one copy loses its lineage in `1` and the other its lineage in `0`. The root
of the observed tree is the duplication; its children are the genes of `0` and of `1`, whose species
are disjoint, so Algorithm 1 tags it as a speciation. -/
theorem tagging_can_fail :
    ∃ (M : GDLModel (Fin 2)) (h : History), M.condLaw h ≠ 0 ∧
      ∃ U ∈ (M.obs h).internal,
        (M.obs h).spec U ≠ tagSpec (M.obs h).clusters (M.obs h).label U := by
  set M := prop3CherryModel
  set h₀ : History := .dup (.spec .leaf .loss) (.spec .loss .leaf)
  have hleft : M.left univ = {0} := rfl
  have hright : M.right univ = {1} := by
    simp only [AstralProChallenge.GDLModel.right, hleft]
    decide
  have hg : M.genes univ h₀ = [0, 1] := by
    simp [h₀, genes, hleft, hright]
  -- the probability of the history
  have hedge0 : M.edge {0} = 1 := by
    simp only [AstralProChallenge.GDLModel.edge, M, prop3CherryModel, prop3Cherry]
    rw [ite_eq_right (by decide)]
  have hedge1 : M.edge {1} = 1 := by
    simp only [AstralProChallenge.GDLModel.edge, M, prop3CherryModel, prop3Cherry]
    rw [ite_eq_right (by decide)]
  have hleaf : ∀ A : Finset (Fin 2), #A = 1 → M.edge A = 1 → 0 < M.edgeProb A (M.edge A) .leaf :=
    fun A hA he => by
      simp only [edgeProb, hA, ↓reduceIte]
      exact Real.exp_pos _
  have hloss : ∀ A : Finset (Fin 2), M.edge A = 1 → 0 < M.edgeProb A (M.edge A) .loss :=
    fun A he => by
      simp only [edgeProb, he]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x _ => ?_) one_pos
      exact mul_pos (by simp [M, prop3CherryModel]) (Real.exp_pos _)
  have h2 : 2 ≤ #(univ : Finset (Fin 2)) := by simp
  set a := M.edgeProb {0} (M.edge {0}) .leaf * M.edgeProb {1} (M.edge {1}) .loss
  set b := M.edgeProb {0} (M.edge {0}) .loss * M.edgeProb {1} (M.edge {1}) .leaf
  have ha0 : 0 < a := mul_pos (hleaf _ (by simp) hedge0) (hloss _ hedge1)
  have hb0 : 0 < b := mul_pos (hloss _ hedge0) (hleaf _ (by simp) hedge1)
  have hP : ∀ t, M.edgeProb univ t (.spec .leaf .loss) =
      Real.exp (-(M.dupRate + M.lossRate) * t) * a := fun t => by
    rw [edgeProb.eq_3, ite_eq_left h2, hleft, hright]
  have hQ : ∀ t, M.edgeProb univ t (.spec .loss .leaf) =
      Real.exp (-(M.dupRate + M.lossRate) * t) * b := fun t => by
    rw [edgeProb.eq_3, ite_eq_left h2, hleft, hright]
  have hlaw : M.law h₀ ≠ 0 := by
    refine ne_of_gt ?_
    simp only [AstralProChallenge.GDLModel.law, h₀, edgeProb.eq_2, hP, hQ]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x _ => ?_)
      (by simp [M, prop3CherryModel])
    exact mul_pos (mul_pos (by simp [M, prop3CherryModel]) (Real.exp_pos _))
      (mul_pos (mul_pos (Real.exp_pos _) ha0) (mul_pos (Real.exp_pos _) hb0))
  have hsurv : M.Survives h₀ := by
    simp [AstralProChallenge.GDLModel.Survives, hg]
  have hcond : M.condLaw h₀ ≠ 0 := by
    simp only [AstralProChallenge.GDLModel.condLaw, hsurv, ↓reduceIte]
    exact div_ne_zero hlaw (GDLModel.survival_pos M).ne'
  -- the observed gene tree: the root is the duplication, its children the two genes
  obtain ⟨hT, -⟩ := M.observed_isReconciled hlaw hsurv
  have hev : M.events univ 0 h₀ = [(range 2 |>.map (addLeftEmbedding 0), false,
      range 1 |>.map (addLeftEmbedding 0))] := by
    simp [h₀, events, genes, hleft, hright]
  have hm : (M.obs h₀).m = 2 := by
    show (M.genes univ h₀).length = 2
    rw [hg]
    rfl
  have hspec : (M.obs h₀).spec univ = false := by
    show (M.events univ 0 h₀).any (fun e => decide (toFin _ e.1 = univ) && e.2.1) = false
    rw [hev]
    simp
  set G := M.obs h₀
  have hH := hT.binary.1
  let i₀ : Fin G.m := ⟨0, by omega⟩
  let i₁ : Fin G.m := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hunion : {i₀} ∪ {i₁} = (univ : Finset (Fin G.m)) := eq_univ_of_forall fun x => by
    have := x.2
    simp only [mem_union, mem_singleton, i₀, i₁, Fin.ext_iff]
    omega
  have hch := hH.childClusters_eq_pair (hH.2.1 i₀) (hH.2.1 i₁) (disjoint_singleton.2 hi) hunion
  have hlab : G.label i₀ ≠ G.label i₁ := by
    simp [G, i₀, i₁, GDLModel.obs, AstralProChallenge.GDLModel.observed, hg]
  have htag : tagSpec G.clusters G.label univ = true :=
    (tagSpec_iff (A := {i₀}) (B := {i₁}) hT.binary G.label hH.1 (by rw [hch]; simp)
      (by rw [hch]; simp) (fun h => hi (singleton_inj.1 h))).2
      (by rw [image_singleton, image_singleton]; exact disjoint_singleton.2 hlab)
  refine ⟨M, h₀, hcond, univ, mem_filter.2 ⟨hH.1, ?_⟩, ?_⟩
  · rw [card_univ, Fintype.card_fin, hm]
  · rw [hspec, htag]
    decide

end AstralPro
