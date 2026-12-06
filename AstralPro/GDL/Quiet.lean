module

public import AstralPro.GDL.Model

/-!
# The history with no event

The history `M.quiet univ` of a gene family with no duplication and no loss: one lineage follows
each edge of the species tree and splits in two at each of its internal nodes. Its observed gene
tree has one gene in each species, in the left-to-right order of the species tree
(`GDLModel.thm2_genes_quiet`), so that its labels are a bijection onto the species
(`GDLModel.thm2_bijective_label_quiet`); its clusters, genes replaced by their species, are the
clusters of the species tree (`GDLModel.thm2_image_species_quiet`); and all its internal nodes are
speciations (`GDLModel.thm2_spec_quiet`). The family survives (`GDLModel.thm2_survives_quiet`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GDLModel

variable (M : GDLModel X)

private theorem quiet_isHierarchy : IsHierarchy M.σ.clusters :=
  ⟨M.σ.univ_mem, M.σ.singleton_mem, M.σ.nonempty_of_mem, M.σ.laminar⟩

/-- The left and right clusters of an internal node of the species tree are its two children: they
are clusters strictly inside it, disjoint, with union the node, and every cluster strictly inside it
is inside one of them. -/
private theorem quiet_children {A : Finset X} (hA : A ∈ M.σ.clusters) (h2 : 2 ≤ #A) :
    M.left A ∈ M.σ.clusters ∧ M.right A ∈ M.σ.clusters ∧ M.left A ⊂ A ∧ M.right A ⊂ A ∧
      Disjoint (M.left A) (M.right A) ∧ M.left A ∪ M.right A = A ∧
      ∀ B ∈ M.σ.clusters, B ⊂ A → B ⊆ M.left A ∨ B ⊆ M.right A := by
  obtain ⟨B, hB, C, hC, hBC, hBCA⟩ := M.binary A hA h2
  have hch : childClusters M.σ.clusters A = {B, C} :=
    (quiet_isHierarchy M).childClusters_eq_pair hB hC hBC hBCA
  have hl : M.left A ∈ childClusters M.σ.clusters A := M.left_mem A hA h2
  have hLR : childClusters M.σ.clusters A = {M.left A, M.right A} ∧
      Disjoint (M.left A) (M.right A) ∧ M.left A ∪ M.right A = A := by
    rw [hch, mem_insert, mem_singleton] at hl
    rcases hl with hl | hl
    · have hr : M.right A = C := by
        rw [AstralProChallenge.GDLModel.right, hl, ← hBCA, union_sdiff_left,
          sdiff_eq_self_of_disjoint hBC.symm]
      rw [hl, hr]
      exact ⟨hch, hBC, hBCA⟩
    · have hr : M.right A = B := by
        rw [AstralProChallenge.GDLModel.right, hl, ← hBCA, union_sdiff_right,
          sdiff_eq_self_of_disjoint hBC]
      rw [hl, hr, pair_comm]
      exact ⟨hch, hBC.symm, by rw [union_comm, hBCA]⟩
  obtain ⟨hch', hdisj, hunion⟩ := hLR
  have hmem : ∀ D ∈ childClusters M.σ.clusters A, D ∈ M.σ.clusters ∧ D ⊂ A := fun D hD =>
    ⟨(mem_childClusters.1 hD).1, (mem_childClusters.1 hD).2.1⟩
  have hL := hmem (M.left A) (by rw [hch']; simp)
  have hR := hmem (M.right A) (by rw [hch']; simp)
  refine ⟨hL.1, hR.1, hL.2, hR.2, hdisj, hunion, fun D hD hDA => ?_⟩
  obtain ⟨E, hE, hDE⟩ := (quiet_isHierarchy M).exists_mem_childClusters_superset hD hDA
  rw [hch', mem_insert, mem_singleton] at hE
  rcases hE with rfl | rfl
  · exact Or.inl hDE
  · exact Or.inr hDE

/-- At an internal node, the lineage with no event splits into the lineages with no event of the two
children. -/
private theorem quiet_of_two_le {A : Finset X} (hA : A ∈ M.σ.clusters) (h2 : 2 ≤ #A) :
    M.quiet A = .spec (M.quiet (M.left A)) (M.quiet (M.right A)) := by
  obtain ⟨-, -, hL, hR, -⟩ := quiet_children M hA h2
  rw [AstralProChallenge.GDLModel.quiet.eq_1]
  split_ifs with h
  · rfl
  · exact absurd ⟨h2, card_lt_card hL, card_lt_card hR⟩ h

/-- At a leaf, the lineage with no event reaches the leaf. -/
private theorem quiet_of_lt_two {A : Finset X} (h2 : ¬ 2 ≤ #A) : M.quiet A = .leaf := by
  rw [AstralProChallenge.GDLModel.quiet.eq_1]
  split_ifs with h
  · exact absurd h.1 h2
  · rfl

/-- **The genes of the history with no event**: below a cluster `A` of the species tree, one gene
in each species of `A`, from left to right. -/
theorem thm2_genes_quiet {A : Finset X} (hA : A ∈ M.σ.clusters) :
    (M.genes A (M.quiet A)).Nodup ∧ (M.genes A (M.quiet A)).toFinset = A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases h2 : 2 ≤ #A
  · obtain ⟨hL, hR, hLA, hRA, hdisj, hunion, -⟩ := quiet_children M hA h2
    obtain ⟨n₁, t₁⟩ := ih _ (hn ▸ card_lt_card hLA) hL rfl
    obtain ⟨n₂, t₂⟩ := ih _ (hn ▸ card_lt_card hRA) hR rfl
    rw [quiet_of_two_le M hA h2, AstralProChallenge.GDLModel.genes.eq_3]
    refine ⟨List.nodup_append.2 ⟨n₁, n₂, fun a ha b hb hab => ?_⟩, by
      rw [List.toFinset_append, t₁, t₂, hunion]⟩
    subst hab
    have h₁ : a ∈ M.left A := t₁ ▸ List.mem_toFinset.2 ha
    have h₂ : a ∈ M.right A := t₂ ▸ List.mem_toFinset.2 hb
    exact disjoint_left.1 hdisj h₁ h₂
  · rw [quiet_of_lt_two M h2, AstralProChallenge.GDLModel.genes.eq_4]
    exact ⟨nodup_toList A, toList_toFinset A⟩

/-- The species at the positions `S` of the list `W`. -/
private def spAt (W : List X) (S : Finset ℕ) : Finset X :=
  (AstralProChallenge.GDLModel.toFin W.length S).image W.get

omit [Fintype X] in
/-- The species at the positions of a block `L` of the list `W` are those of `L`. -/
private theorem spAt_block {W L rest : List X} {o : ℕ} (h : W.drop o = L ++ rest) :
    spAt W ((range L.length).map (addLeftEmbedding o)) = L.toFinset := by
  have hlen : W.length - o = L.length + rest.length := by
    have := congrArg List.length h
    rwa [List.length_drop, List.length_append] at this
  have hget : ∀ j (hj : j < L.length), W[o + j]'(by omega) = L[j] := by
    intro j hj
    have h1 : (W.drop o)[j]'(by rw [h, List.length_append]; omega) = W[o + j]'(by omega) :=
      List.getElem_drop
    rw [← h1]
    simp only [h, List.getElem_append_left hj]
  ext x
  simp only [spAt, AstralProChallenge.GDLModel.toFin, mem_image, mem_filter, mem_univ, true_and,
    mem_map, mem_range, addLeftEmbedding_apply, List.mem_toFinset]
  constructor
  · rintro ⟨i, ⟨j, hj, hij⟩, rfl⟩
    have : W.get i = L[j] := by
      rw [← hget j hj]
      simp only [List.get_eq_getElem, hij]
    rw [this]
    exact List.getElem_mem hj
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨o + j, by omega⟩, ⟨j, hj, rfl⟩, by simp only [List.get_eq_getElem, hget j hj]⟩

/-- **The internal nodes of the history with no event**, below the lineage entering the edge above
the cluster `A`, its genes at the positions from `o` on in the list `W`: each is a speciation, its
genes are those of a cluster of the species tree, and each cluster of the species tree inside `A`
with two species or more is one of them. -/
private theorem events_quiet (W : List X) {A : Finset X} (hA : A ∈ M.σ.clusters) {o : ℕ}
    {rest : List X} (hW : W.drop o = M.genes A (M.quiet A) ++ rest) :
    (∀ e ∈ M.events A o (M.quiet A), e.2.1 = true ∧ spAt W e.1 ∈ M.σ.clusters) ∧
      ∀ B ∈ M.σ.clusters, B ⊆ A → 2 ≤ #B → ∃ e ∈ M.events A o (M.quiet A), spAt W e.1 = B := by
  induction hn : #A using Nat.strong_induction_on generalizing A o rest with
  | _ n ih =>
  by_cases h2 : 2 ≤ #A
  · obtain ⟨hL, hR, hLA, hRA, -, hunion, hsub⟩ := quiet_children M hA h2
    have g₁ := thm2_genes_quiet M hL
    have g₂ := thm2_genes_quiet M hR
    have hl₁ : 0 < (M.genes (M.left A) (M.quiet (M.left A))).length := by
      rw [← List.toFinset_card_of_nodup g₁.1, g₁.2]
      exact card_pos.2 (M.σ.nonempty_of_mem _ hL)
    have hl₂ : 0 < (M.genes (M.right A) (M.quiet (M.right A))).length := by
      rw [← List.toFinset_card_of_nodup g₂.1, g₂.2]
      exact card_pos.2 (M.σ.nonempty_of_mem _ hR)
    have hgA : M.genes A (M.quiet A) =
        M.genes (M.left A) (M.quiet (M.left A)) ++ M.genes (M.right A) (M.quiet (M.right A)) := by
      rw [quiet_of_two_le M hA h2, AstralProChallenge.GDLModel.genes.eq_3]
    have hW₁ : W.drop o = M.genes (M.left A) (M.quiet (M.left A)) ++
        (M.genes (M.right A) (M.quiet (M.right A)) ++ rest) := by
      rw [hW, hgA, List.append_assoc]
    have hW₂ : W.drop (o + (M.genes (M.left A) (M.quiet (M.left A))).length) =
        M.genes (M.right A) (M.quiet (M.right A)) ++ rest := by
      rw [← List.drop_drop, hW₁, List.drop_left]
    obtain ⟨ih₁a, ih₁b⟩ := ih _ (hn ▸ card_lt_card hLA) hL hW₁ rfl
    obtain ⟨ih₂a, ih₂b⟩ := ih _ (hn ▸ card_lt_card hRA) hR hW₂ rfl
    set head : Finset ℕ × Bool × Finset ℕ :=
      ((range ((M.genes (M.left A) (M.quiet (M.left A))).length +
          (M.genes (M.right A) (M.quiet (M.right A))).length)).map (addLeftEmbedding o), true,
        (range (M.genes (M.left A) (M.quiet (M.left A))).length).map (addLeftEmbedding o))
      with hhead_def
    have hev : M.events A o (M.quiet A) = head ::
        (M.events (M.left A) o (M.quiet (M.left A)) ++
          M.events (M.right A) (o + (M.genes (M.left A) (M.quiet (M.left A))).length)
            (M.quiet (M.right A))) := by
      rw [quiet_of_two_le M hA h2, AstralProChallenge.GDLModel.events.eq_4]
      simp only [hl₁, hl₂, and_self, ite_true, List.cons_append, List.nil_append, hhead_def]
    have hhead : spAt W head.1 = A := by
      have := spAt_block (hW.trans (by rw [hgA]))
      rw [List.length_append] at this
      rw [hhead_def, this, List.toFinset_append, g₁.2, g₂.2, hunion]
    refine ⟨fun e he => ?_, fun B hB hBA hB2 => ?_⟩
    · rw [hev] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, hhead ▸ hA⟩
      rcases List.mem_append.1 he with he | he
      · exact ih₁a e he
      · exact ih₂a e he
    · by_cases hBeq : B = A
      · exact ⟨head, by rw [hev]; exact List.mem_cons_self, hhead.trans hBeq.symm⟩
      rcases hsub B hB (ssubset_of_subset_of_ne hBA hBeq) with h | h
      · obtain ⟨e, he, heB⟩ := ih₁b B hB h hB2
        exact ⟨e, by rw [hev]; exact List.mem_cons_of_mem _ (List.mem_append_left _ he), heB⟩
      · obtain ⟨e, he, heB⟩ := ih₂b B hB h hB2
        exact ⟨e, by rw [hev]; exact List.mem_cons_of_mem _ (List.mem_append_right _ he), heB⟩
  · rw [quiet_of_lt_two M h2, AstralProChallenge.GDLModel.events.eq_2]
    refine ⟨fun e he => absurd he List.not_mem_nil, fun B _ hBA hB2 => ?_⟩
    exact absurd ((hB2.trans (card_le_card hBA))) h2

/-- **The family with no event survives**: it has one gene in each species. -/
theorem thm2_survives_quiet : M.Survives (M.quiet univ) := by
  obtain ⟨x, -⟩ := M.σ.nonempty_of_mem univ M.σ.univ_mem
  have h := (thm2_genes_quiet M M.σ.univ_mem).2
  show M.genes univ (M.quiet univ) ≠ []
  intro hnil
  rw [hnil, List.toFinset_nil] at h
  exact absurd (h ▸ mem_univ x) (notMem_empty x)

/-- **The labels of the gene tree with no event** are a bijection from its genes onto the
species. -/
theorem thm2_bijective_label_quiet : Function.Bijective (M.obs (M.quiet univ)).label := by
  obtain ⟨hnd, hfin⟩ := thm2_genes_quiet M M.σ.univ_mem
  refine ⟨List.nodup_iff_injective_get.1 hnd, fun x => ?_⟩
  have hx : x ∈ M.genes univ (M.quiet univ) := List.mem_toFinset.1 (by rw [hfin]; exact mem_univ x)
  exact List.mem_iff_get.1 hx

/-- **The clusters of the gene tree with no event** are those of the species tree, each gene
replaced by its species. -/
theorem thm2_image_species_quiet :
    (M.obs (M.quiet univ)).clusters.image (M.obs (M.quiet univ)).species = M.σ.clusters := by
  set W := M.genes univ (M.quiet univ) with hW
  obtain ⟨hnd, hfin⟩ := thm2_genes_quiet M M.σ.univ_mem
  obtain ⟨hEa, hEb⟩ := events_quiet M W M.σ.univ_mem (o := 0) (rest := [])
    (by rw [List.drop_zero, List.append_nil])
  have hsurj := (thm2_bijective_label_quiet M).2
  have hcl : (M.obs (M.quiet univ)).clusters = insert univ ((univ.image fun i => {i}) ∪
      ((M.events univ 0 (M.quiet univ)).map fun e =>
        AstralProChallenge.GDLModel.toFin (M.obs (M.quiet univ)).m e.1).toFinset) := rfl
  have hsp : ∀ U, (M.obs (M.quiet univ)).species U = U.image (M.obs (M.quiet univ)).label :=
    fun _ => rfl
  ext B
  rw [mem_image]
  constructor
  · rintro ⟨U, hU, rfl⟩
    simp only [hcl, mem_insert, mem_union, mem_image, mem_univ, true_and, List.mem_toFinset,
      List.mem_map] at hU
    rcases hU with rfl | ⟨i, -, rfl⟩ | ⟨e, he, rfl⟩
    · have : (univ : Finset (Fin (M.obs (M.quiet univ)).m)).image (M.obs (M.quiet univ)).label =
          univ := by
        ext x
        simp only [mem_image, mem_univ, true_and, iff_true]
        exact hsurj x
      rw [hsp, this]
      exact M.σ.univ_mem
    · rw [hsp, image_singleton]
      exact M.σ.singleton_mem _
    · exact (hEa e he).2
  · intro hB
    obtain ⟨x, hx⟩ := M.σ.nonempty_of_mem B hB
    by_cases hB2 : 2 ≤ #B
    · obtain ⟨e, he, heB⟩ := hEb B hB (subset_univ B) hB2
      refine ⟨AstralProChallenge.GDLModel.toFin (M.obs (M.quiet univ)).m e.1, ?_, heB⟩
      simp only [hcl, mem_insert, mem_union, List.mem_toFinset, List.mem_map]
      exact Or.inr (Or.inr ⟨e, he, rfl⟩)
    · have hB1 : B = {x} := by
        have : #B = 1 := by have := card_pos.2 ⟨x, hx⟩; omega
        obtain ⟨y, rfl⟩ := card_eq_one.1 this
        rw [mem_singleton.1 hx]
      obtain ⟨i, hi⟩ := hsurj x
      refine ⟨{i}, ?_, ?_⟩
      · simp only [hcl, mem_insert, mem_union, mem_image]
        exact Or.inr (Or.inl ⟨i, mem_univ _, rfl⟩)
      · rw [hsp, image_singleton, hi, hB1]

/-- **The gene tree with no event has only speciations**. -/
theorem thm2_spec_quiet :
    ∀ U ∈ (M.obs (M.quiet univ)).internal, (M.obs (M.quiet univ)).spec U = true := by
  set W := M.genes univ (M.quiet univ) with hW
  obtain ⟨hnd, hfin⟩ := thm2_genes_quiet M M.σ.univ_mem
  obtain ⟨hEa, hEb⟩ := events_quiet M W M.σ.univ_mem (o := 0) (rest := [])
    (by rw [List.drop_zero, List.append_nil])
  have hcl : (M.obs (M.quiet univ)).clusters = insert univ ((univ.image fun i => {i}) ∪
      ((M.events univ 0 (M.quiet univ)).map fun e =>
        AstralProChallenge.GDLModel.toFin (M.obs (M.quiet univ)).m e.1).toFinset) := rfl
  have hspec : ∀ U, (M.obs (M.quiet univ)).spec U = (M.events univ 0 (M.quiet univ)).any
      fun e => decide (AstralProChallenge.GDLModel.toFin (M.obs (M.quiet univ)).m e.1 = U) &&
        e.2.1 :=
    fun _ => rfl
  have hany : ∀ e ∈ M.events univ 0 (M.quiet univ),
      (M.obs (M.quiet univ)).spec (AstralProChallenge.GDLModel.toFin (M.obs (M.quiet univ)).m e.1) =
        true := by
    intro e he
    rw [hspec, List.any_eq_true]
    exact ⟨e, he, by simp [(hEa e he).1]⟩
  intro U hU
  obtain ⟨hUc, hU2⟩ := mem_filter.1 hU
  simp only [hcl, mem_insert, mem_union, mem_image, mem_univ, true_and, List.mem_toFinset,
    List.mem_map] at hUc
  rcases hUc with rfl | ⟨i, -, rfl⟩ | ⟨e, he, rfl⟩
  · -- the root: the event of the root of the species tree
    have hcardW : W.length = Fintype.card X := by
      rw [← List.toFinset_card_of_nodup hnd, hfin, card_univ]
    have h2m : 2 ≤ (M.obs (M.quiet univ)).m := by simpa using hU2
    have h2X : 2 ≤ #(univ : Finset X) := by
      rw [card_univ, ← hcardW]
      exact h2m
    obtain ⟨e, he, heB⟩ := hEb univ M.σ.univ_mem (subset_refl _) h2X
    have hinj : Function.Injective W.get := (thm2_bijective_label_quiet M).1
    have heq : AstralProChallenge.GDLModel.toFin (M.obs (M.quiet univ)).m e.1 = univ := by
      refine eq_univ_of_card _ ?_
      have hc := congrArg Finset.card heB
      rw [spAt, card_image_of_injective _ hinj, card_univ] at hc
      change #(AstralProChallenge.GDLModel.toFin W.length e.1) = Fintype.card (Fin W.length)
      rw [hc, Fintype.card_fin, hcardW]
    rw [← heq]
    exact hany e he
  · simp at hU2
  · exact hany e he

end GDLModel

end AstralPro
