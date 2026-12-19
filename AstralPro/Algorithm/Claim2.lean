module

public import AstralPro.Algorithm.Theorem1
public import Astral.Approach.Relabel
public import Astral.Approach.Theorem1

/-!
# Claim 2: on gene trees with only speciations, ASTRAL-Pro is ASTRAL

Zhang et al. 2020, Claim 2 and "Statistical Consistency" ("When the input set `𝒢` has only speciation
nodes, the MLQST problem reduces to the MQSST problem solved by ASTRAL"). With only speciations, every
quartet of genes on four species is an SQ, alone in its equivalence class, so the per-locus score is
the quartet score, whatever the rooting (`plScore_eq_quartets`). For gene trees with one gene in each
species, this is ASTRAL's objective (`plScore_eq_score`), and ASTRAL-Pro and ASTRAL return the same
trees (`claim2`): both return exactly the optimal trees of one objective.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- All the internal nodes of `G` are tagged as speciations. -/
def GeneTree.OnlySpeciations (G : GeneTree X) : Prop := ∀ U ∈ G.internal, G.spec U = true

/-- The unrooted tree on species of a gene tree with one gene in each species: the sides of the
splits of its clusters, each gene replaced by its species. -/
def GeneTree.speciesTree (G : GeneTree X) : Finset (Finset X) :=
  unroot (G.clusters.image G.species)

/-! ### Gene trees with only speciations -/

namespace GeneTree

variable {G : GeneTree X}

omit [Fintype X] in
/-- The right child of an internal node of a tagged tree is its other child. -/
private theorem claim2_right_mem (hG : G.IsTagged) {U : Finset (Fin G.m)} (hU : U ∈ G.clusters)
    (h2 : 2 ≤ #U) : G.right U ∈ childClusters G.clusters U := by
  have hH := hG.binary.1
  have hc := (isBinaryHierarchy_iff_card_childClusters.1 hG.binary).2 U hU h2
  have hL := hG.left_mem U hU h2
  obtain ⟨A, B, hAB, hch⟩ := card_eq_two.1 hc
  have hA : A ∈ childClusters G.clusters U := hch ▸ mem_insert_self _ _
  have hB : B ∈ childClusters G.clusters U := hch ▸ by simp
  have hd := hH.disjoint_of_mem_childClusters hA hB hAB
  have hcov : A ∪ B = U := by
    have := hH.sup_childClusters h2
    rw [hch] at this
    simpa using this
  have hUA : U \ A = B := by rw [← hcov, union_sdiff_cancel_left hd]
  have hUB : U \ B = A := by rw [← hcov, union_sdiff_cancel_right hd]
  rw [hch] at hL
  unfold GeneTree.right
  rcases mem_insert.1 hL with e | e
  · rw [e, hUA]
    exact hB
  · rw [mem_singleton.1 e, hUB]
    exact hA

omit [Fintype X] in
/-- **Distinct genes are in distinct species** when every node is a speciation: the least common
ancestor `U` of two genes is a speciation, so the species below its two children are disjoint, and
the two genes lie below different children of `U`, since a child holding both would be a smaller
common ancestor. -/
private theorem claim2_label_injective (hG : G.IsTagged) (hS : G.OnlySpeciations) :
    Function.Injective G.label := by
  intro x y hxy
  by_contra hne
  have hH := hG.binary.1
  have hT : ({x, y} : Finset (Fin G.m)).Nonempty := insert_nonempty _ _
  have hU : lca G.clusters {x, y} ∈ G.clusters := hH.lca_mem hT
  have hxyU : ({x, y} : Finset (Fin G.m)) ⊆ lca G.clusters {x, y} := subset_lca _ _
  have h2 : 2 ≤ #(lca G.clusters {x, y}) := by
    have := card_le_card hxyU
    rwa [card_pair hne] at this
  have hdis := hG.disjoint_of_spec _ hU h2 (hS _ (mem_filter.2 ⟨hU, h2⟩))
  have hL := hG.left_mem _ hU h2
  have hR := claim2_right_mem hG hU h2
  -- a child holding both genes would hold their least common ancestor
  have hnot : ∀ C ∈ childClusters G.clusters (lca G.clusters {x, y}), ¬ (x ∈ C ∧ y ∈ C) := by
    rintro C hC ⟨hx, hy⟩
    obtain ⟨hCH, hCU, -⟩ := mem_childClusters.1 hC
    have : lca G.clusters {x, y} ⊆ C := lca_subset hCH (by simp [insert_subset_iff, hx, hy])
    exact not_subset_of_ssubset hCU this
  have hx : x ∈ lca G.clusters {x, y} := hxyU (by simp)
  have hy : y ∈ lca G.clusters {x, y} := hxyU (by simp)
  by_cases hxL : x ∈ G.left (lca G.clusters {x, y})
  · have hyR : y ∈ G.right (lca G.clusters {x, y}) :=
      mem_sdiff.2 ⟨hy, fun hyL => hnot _ hL ⟨hxL, hyL⟩⟩
    refine disjoint_left.1 hdis (mem_image_of_mem G.label hxL) ?_
    rw [hxy]
    exact mem_image_of_mem G.label hyR
  · have hxR : x ∈ G.right (lca G.clusters {x, y}) := mem_sdiff.2 ⟨hx, hxL⟩
    have hyL : y ∈ G.left (lca G.clusters {x, y}) := by
      by_contra hyL
      exact hnot _ hR ⟨hxR, mem_sdiff.2 ⟨hy, hyL⟩⟩
    refine disjoint_left.1 hdis (mem_image_of_mem G.label hyL) ?_
    rw [← hxy]
    exact mem_image_of_mem G.label hxR

omit [Fintype X] in
/-- With only speciations, every quartet of genes is an SQ: its genes are in four species, and the
least common ancestor of any three of them, an internal node, is a speciation. -/
private theorem claim2_isSQ (hG : G.IsTagged) (hS : G.OnlySpeciations) {Q : Finset (Fin G.m)}
    (hQ : #Q = 4) : G.IsSQ Q := by
  refine ⟨hQ, ?_, fun T _ hT => ?_⟩
  · unfold GeneTree.species
    rw [card_image_of_injective _ (claim2_label_injective hG hS), hQ]
  · have hTne : T.Nonempty := card_pos.1 (by omega)
    have h2 : 2 ≤ #(G.lcaOf T) := by
      have := card_le_card (subset_lca G.clusters T)
      unfold GeneTree.lcaOf
      omega
    exact hS _ (mem_filter.2 ⟨hG.binary.1.lca_mem hTne, h2⟩)

end GeneTree

omit [Fintype X] in
/-- **The objective with only speciations** (`claim2:quartets`, Claim 2). On a gene tree with only
speciation nodes, the per-locus score of `T` is the number of quartets of genes whose tree on species
matches `T`: the quartet score with missing species, whatever the rooting. -/
theorem plScore_eq_quartets {G : GeneTree X} (hG : G.IsTagged) (hS : G.OnlySpeciations)
    (T : Finset (Finset X)) :
    G.plScore T = #((univ.powersetCard 4).filter fun Q => G.Matches T Q) := by
  -- every quartet of genes is an SQ
  have hsqs : G.sqs = univ.powersetCard 4 :=
    filter_true_of_mem fun Q hQ => GeneTree.claim2_isSQ hG hS (mem_powersetCard.1 hQ).2
  -- each class has one quartet: its species determine its genes
  unfold GeneTree.plScore
  rw [hsqs]
  exact card_image_of_injOn fun Q₁ _ Q₂ _ h =>
    image_injective (GeneTree.claim2_label_injective hG hS) (Prod.ext_iff.1 h).1

/-! ### Gene trees with one gene in each species -/

/-- On four species, an unrooted tree displaying the quartet tree `s` induces the tree with the
pendant edges and the cherries of `s`: its sides are the sets of one and of three of the four species,
and the cherries of `s`. -/
private theorem claim2_speciesSides_eq {U : Finset (Finset X)} (hU : IsUnrootedTree U)
    {q : Finset X} (hq : #q = 4) {s : QuartetTree X} (hs : s ∈ treesOn q) (hd : Displays U s) :
    speciesSides U q = (q.powerset.filter fun B => #B = 1 ∨ #B = 3) ∪ s.val := by
  have hX : 2 ≤ Fintype.card X := by
    have := card_le_univ q
    omega
  have hSF := hU.isSplitFamily hX
  have hsq : s.taxa = q := mem_treesOn.1 hs
  -- a side `A` with the trace `B` on `q`
  have mk : ∀ {A B : Finset X}, A ∈ U → A ∩ q = B → B.Nonempty → (q \ A).Nonempty →
      B ∈ speciesSides U q := fun {A B} hA he hne hne' =>
    mem_image.2 ⟨A, mem_filter.2 ⟨hA, he ▸ hne, hne'⟩, he⟩
  ext B
  constructor
  · intro hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    obtain ⟨hAU, hne, hne'⟩ := mem_filter.1 hA
    have hcard : #(A ∩ q) + #(q \ A) = 4 := by
      rw [← hq, inter_comm]
      exact card_inter_add_card_sdiff q A
    have h1 := card_pos.2 hne
    have h1' := card_pos.2 hne'
    by_cases h2 : #(A ∩ q) = 2
    · -- a cherry: the quartet tree it defines is displayed, so it is `s`
      refine mem_union_right _ ?_
      have he := hU.displays_unique (displays_quartetOfCherry hAU hq h2) hd
        (by rw [quartetOfCherry_taxa, hsq])
      rw [← he]
      simp
    · exact mem_union_left _ (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, by omega⟩)
  · intro hB
    rcases mem_union.1 hB with hB | hB
    · obtain ⟨hBq, h13⟩ := mem_filter.1 hB
      have hBq := mem_powerset.1 hBq
      have hcard : #B + #(q \ B) = 4 := by
        rw [← hq, add_comm]
        exact card_sdiff_add_card_eq_card hBq
      rcases h13 with h1 | h3
      · -- a pendant edge
        obtain ⟨x, rfl⟩ := card_eq_one.1 h1
        have hxq : x ∈ q := hBq (mem_singleton_self x)
        exact mk (hSF.singleton_mem x) (singleton_inter_of_mem hxq) (singleton_nonempty x)
          (card_pos.1 (by omega))
      · -- the complement of a pendant edge
        obtain ⟨x, hx⟩ := card_eq_one.1 (show #(q \ B) = 1 by omega)
        have hxq : x ∈ q := (mem_sdiff.1 (hx ▸ mem_singleton_self x : x ∈ q \ B)).1
        refine mk (hSF.compl_mem _ (hSF.singleton_mem x)) ?_ (card_pos.1 (by omega))
          ⟨x, mem_sdiff.2 ⟨hxq, by simp⟩⟩
        rw [inter_comm, ← sdiff_eq_inter_compl, ← hx, Finset.sdiff_sdiff_eq_self hBq]
    · -- a cherry of `s`: the trace of the side displaying `s`, or of its complement
      obtain ⟨A, hA, hAs⟩ := hd
      rw [hsq] at hAs
      have hpair := s.eq_pair_of_mem hAs
      rw [hsq] at hpair
      have hc2 : #(A ∩ q) = 2 := s.card_of_mem hAs
      have hcard : #(A ∩ q) + #(q \ A) = 4 := by
        rw [← hq, inter_comm]
        exact card_inter_add_card_sdiff q A
      rw [hpair] at hB
      rcases mem_insert.1 hB with rfl | hB
      · exact mk hA rfl (card_pos.1 (by omega)) (card_pos.1 (by omega))
      · rw [mem_singleton.1 hB, sdiff_inter_self_right]
        refine mk (hSF.compl_mem A hA) ?_ (card_pos.1 (by omega)) ?_
        · rw [inter_comm, ← sdiff_eq_inter_compl]
        · rw [sdiff_compl, inter_comm]
          exact card_pos.1 (by omega)

/-- A binary tree `T` and an unrooted tree `T'` induce the same tree on four species exactly when
they display the same quartet tree on them. -/
private theorem claim2_speciesSides_eq_iff {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsUnrootedTree T') {q : Finset X} (hq : #q = 4) :
    speciesSides T' q = speciesSides T q ↔ ∃ s ∈ treesOn q, Displays T s ∧ Displays T' s := by
  constructor
  · intro h
    obtain ⟨s, hs, hTs⟩ := hT.exists_displays hq
    refine ⟨s, hs, hTs, ?_⟩
    have hsq : s.taxa = q := mem_treesOn.1 hs
    obtain ⟨A, hA, hAs⟩ := hTs
    rw [hsq] at hAs
    have hc2 : #(A ∩ q) = 2 := s.card_of_mem hAs
    have hcard : #(A ∩ q) + #(q \ A) = 4 := by
      rw [← hq, inter_comm]
      exact card_inter_add_card_sdiff q A
    have hmem : A ∩ q ∈ speciesSides T q :=
      mem_image.2 ⟨A, mem_filter.2 ⟨hA, card_pos.1 (by omega), card_pos.1 (by omega)⟩, rfl⟩
    rw [← h] at hmem
    obtain ⟨A', hA', he⟩ := mem_image.1 hmem
    exact ⟨A', (mem_filter.1 hA').1, by rw [hsq, he]; exact hAs⟩
  · rintro ⟨s, hs, hTs, hT's⟩
    rw [claim2_speciesSides_eq hT' hq hs hT's, claim2_speciesSides_eq hT.isUnrootedTree hq hs hTs]

namespace GeneTree

variable {G : GeneTree X}

/-- With one gene in each species, the tree that `G` induces on a set `Q` of genes, genes replaced by
species, is the tree that its unrooted tree on species induces on the species of `Q`. -/
private theorem claim2_geneSides_eq (hb : Function.Bijective G.label) (Q : Finset (Fin G.m)) :
    G.geneSides Q = speciesSides G.speciesTree (G.species Q) := by
  have hinter : ∀ C, G.species (C ∩ Q) = G.species C ∩ G.species Q := fun C =>
    image_inter _ _ hb.1
  have hsd : ∀ C, G.species (Q \ C) = G.species Q \ G.species C := fun C => image_sdiff _ _ hb.1
  have hne : ∀ A, (G.species A).Nonempty ↔ A.Nonempty := fun A => image_nonempty
  have hsuniv : G.species univ = univ := by
    ext x
    simp only [GeneTree.species, mem_image, mem_univ, true_and, iff_true]
    exact hb.2 x
  have huniv : ∀ C, G.species C = univ ↔ C = univ := fun C => by
    rw [← hsuniv]
    exact (image_injective hb.1).eq_iff
  ext B
  simp only [GeneTree.geneSides, speciesSides, mem_union, mem_image, mem_filter]
  constructor
  · rintro (⟨C, ⟨hC, hCQ, hQC⟩, rfl⟩ | ⟨C, ⟨hC, hCQ, hQC⟩, rfl⟩)
    · refine ⟨G.species C, ⟨mem_unroot.2 (Or.inl ⟨mem_image_of_mem _ hC, fun h => hQC ?_⟩), ?_,
        ?_⟩, (hinter C).symm⟩
      · rw [(huniv C).1 h]
        exact subset_univ Q
      · rw [← hinter]
        exact (hne _).2 hCQ
      · rw [← hsd]
        exact (hne _).2 (sdiff_nonempty.2 hQC)
    · refine ⟨(G.species C)ᶜ, ⟨mem_unroot.2 (Or.inr ⟨?_, ?_⟩), ?_, ?_⟩, ?_⟩
      · rw [compl_compl]
        exact mem_image_of_mem _ hC
      · rw [compl_compl]
        exact fun h => hQC ((huniv C).1 h ▸ subset_univ Q)
      · rw [inter_comm, ← sdiff_eq_inter_compl, ← hsd]
        exact (hne _).2 (sdiff_nonempty.2 hQC)
      · rw [sdiff_compl, inter_comm, ← hinter]
        exact (hne _).2 hCQ
      · rw [inter_comm, ← sdiff_eq_inter_compl, hsd]
  · rintro ⟨A, ⟨hA, h1, h2⟩, rfl⟩
    rcases mem_unroot.1 hA with ⟨hA', -⟩ | ⟨hA', -⟩
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hA'
      refine Or.inl ⟨C, ⟨hC, (hne _).1 (by rw [hinter]; exact h1), fun hQC => ?_⟩, hinter C⟩
      rw [← hsd, sdiff_eq_empty_iff_subset.2 hQC] at h2
      exact not_nonempty_empty (image_nonempty.1 h2)
    · obtain ⟨C, hC, hCA⟩ := mem_image.1 hA'
      have hA'' : A = (G.species C)ᶜ := by rw [hCA, compl_compl]
      subst hA''
      refine Or.inr ⟨C, ⟨hC, (hne _).1 ?_, fun hQC => ?_⟩, ?_⟩
      · rw [hinter, inter_comm, ← sdiff_compl]
        exact h2
      · rw [inter_comm, ← sdiff_eq_inter_compl, ← hsd, sdiff_eq_empty_iff_subset.2 hQC] at h1
        exact not_nonempty_empty (image_nonempty.1 h1)
      · rw [hsd, inter_comm, ← sdiff_eq_inter_compl]

/-- The unrooted tree on species of a gene tree with one gene in each species is an unrooted tree. -/
private theorem claim2_isUnrootedTree_speciesTree (hG : G.IsTagged)
    (hb : Function.Bijective G.label) : IsUnrootedTree G.speciesTree :=
  ⟨_, Astral.isHierarchy_relabel (Equiv.ofBijective _ hb) hG.binary.1, rfl⟩

open scoped Classical in
/-- **The quartets matching `T`, counted on species.** With only speciations and one gene in each
species, the quartets of genes whose tree on species matches the binary tree `T` correspond, through
their species, to the quartet trees displayed by both `T` and the unrooted gene tree on species. -/
private theorem claim2_card_matches (hG : G.IsTagged) (hb : Function.Bijective G.label)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    #((univ.powersetCard 4).filter fun Q => G.Matches T Q) =
      #(univ.filter fun s : QuartetTree X => Displays T s ∧ Displays G.speciesTree s) := by
  classical
  have hU := claim2_isUnrootedTree_speciesTree hG hb
  -- the four species of a quartet of genes
  have h1 : #((univ.powersetCard 4).filter fun Q => G.Matches T Q) =
      #((univ.powersetCard 4).filter fun q => speciesSides G.speciesTree q = speciesSides T q) := by
    refine card_bij (fun Q _ => G.species Q) ?_ ?_ ?_
    · intro Q hQ
      obtain ⟨hQ4, hM⟩ := mem_filter.1 hQ
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
      · unfold GeneTree.species
        rw [card_image_of_injective _ hb.1]
        exact (mem_powersetCard.1 hQ4).2
      · rw [← claim2_geneSides_eq hb]
        exact hM
    · intro Q₁ _ Q₂ _ h
      exact image_injective hb.1 h
    · intro q hq
      obtain ⟨hq4, he⟩ := mem_filter.1 hq
      let e := Equiv.ofBijective _ hb
      have hsp : G.species (q.image e.symm) = q := Astral.image_image_symm e q
      refine ⟨q.image e.symm, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩, hsp⟩
      · rw [card_image_of_injective _ e.symm.injective]
        exact (mem_powersetCard.1 hq4).2
      · unfold GeneTree.Matches
        rw [claim2_geneSides_eq hb, hsp]
        exact he
  -- the quartet tree of `T` on them
  have h2 : #(univ.filter fun s : QuartetTree X => Displays T s ∧ Displays G.speciesTree s) =
      #((univ.powersetCard 4).filter fun q => speciesSides G.speciesTree q = speciesSides T q) := by
    refine card_bij (fun s _ => s.taxa) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hTs, hUs⟩ := (mem_filter.1 hs).2
      exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, s.card_taxa⟩,
        (claim2_speciesSides_eq_iff hT hU s.card_taxa).2 ⟨s, mem_treesOn.2 rfl, hTs, hUs⟩⟩
    · intro s₁ hs₁ s₂ hs₂ h
      exact hT.isUnrootedTree.displays_unique (mem_filter.1 hs₁).2.1 (mem_filter.1 hs₂).2.1 h
    · intro q hq
      obtain ⟨hq4, he⟩ := mem_filter.1 hq
      obtain ⟨s, hs, hTs, hUs⟩ :=
        (claim2_speciesSides_eq_iff hT hU (mem_powersetCard.1 hq4).2).1 he
      exact ⟨s, mem_filter.2 ⟨mem_univ _, hTs, hUs⟩, mem_treesOn.1 hs⟩
  rw [h1, h2]

end GeneTree

/-- **The MQSST objective** (`sc:reduce`, Claim 2). For gene trees with only speciations in which
every species has a gene (so exactly one: only speciations make the labels injective), the per-locus
score of a binary tree is ASTRAL's quartet score of it with respect to the unrooted gene trees.
ASTRAL's score, as lean4-astral formalizes it, takes gene trees on all the species; with missing
species the per-locus score is the quartet score of `plScore_eq_quartets`. -/
theorem plScore_eq_score {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (hS : ∀ i, (𝒢 i).OnlySpeciations) (hb : ∀ i, Function.Surjective (𝒢 i).label)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (plScore 𝒢 T : ℝ) = Astral.score (fun i => (𝒢 i).speciesTree) T := by
  classical
  -- each gene tree contributes the quartet trees that it and `T` display
  have hi : ∀ i, (((𝒢 i).plScore T : ℕ) : ℝ) =
      ∑ s : QuartetTree X, if Displays T s ∧ Displays (𝒢 i).speciesTree s then (1 : ℝ) else 0 := by
    intro i
    rw [plScore_eq_quartets (h𝒢 i) (hS i),
      GeneTree.claim2_card_matches (h𝒢 i) ⟨GeneTree.claim2_label_injective (h𝒢 i) (hS i), hb i⟩ hT,
      natCast_card_filter (R := ℝ)]
  -- ASTRAL's score counts, for each quartet tree of `T`, the gene trees displaying it
  unfold plScore Astral.score quartetSupport Astral.geneWeight quartetCount
  push_cast
  simp_rw [hi]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [natCast_card_filter (R := ℝ)]
  by_cases h : Displays T s
  · simp [h]
  · simp [h]

/-! ### The two recursions -/

/-- The results of backtracking in ASTRAL's recursion are the binary trees with clusters in `𝒞` of
largest weight. -/
private theorem claim2_isTraceback_iff {w : QuartetTree X → ℝ} {𝒞 : Finset (Finset X)}
    {C : Finset X} {R : Finset (Finset X)} :
    IsTraceback w 𝒞 C R ↔ IsBinaryClusterTree 𝒞 C R ∧
      ∀ R', IsBinaryClusterTree 𝒞 C R' → treeWeight w R' ≤ treeWeight w R := by
  constructor
  · intro h
    obtain ⟨hR, hval⟩ := h.spec
    refine ⟨hR, fun R' hR' => ?_⟩
    have := hR'.coe_treeWeight_le (w := w)
    rw [hval] at this
    exact_mod_cast this
  · rintro ⟨hR, hmax⟩
    obtain ⟨hR₀, hval, hmax₀⟩ := astralValue_eq_max w 𝒞 ⟨R, hR⟩
    have he : treeWeight w R = treeWeight w (astralTrace w 𝒞 C) :=
      le_antisymm (hmax₀ R hR) (hmax _ hR₀)
    exact Astral.isTraceback_of_eq hR (by rw [hval, he])

/-- **Claim 2** (`claim2`). For gene trees with only speciation nodes in which every species has a
gene, ASTRAL-Pro and ASTRAL, run on the same bipartitions `𝒳`, return the same trees: a tree is an
output of one, under some rule for breaking ties, exactly when it is an output of the other. The
paper's sentence "the tree returned by ASTRAL-Pro is the same as the one returned by ASTRAL" is read
this way, since both choose among optimal trees by a rule for breaking ties that the paper leaves
open. The paper allows missing species; ASTRAL as lean4-astral formalizes it takes gene trees on all
the species, which this statement assumes (with missing species, the two objectives agree by
`plScore_eq_quartets`). The two methods build `X` differently (Algorithm 2 and ASTRAL-III's
heuristics); the claim compares their dynamic programs on one `X`.

Following the paper ("`Σ_{P∈P(S)} w_pro(P) = Σ_{P∈P(S)} W(P)` regardless of rooting"): a rooted tree
is a result of backtracking in either recursion exactly when it is a binary tree with clusters in `X*`
of largest weight. On such a tree, the weight with `w_pro` is the per-locus quartet score of its
unrooted tree (Lemma 4), and the weight with ASTRAL's `W` is twice its quartet score; the two scores
are equal (`plScore_eq_score`), so both recursions maximize the same objective. -/
theorem claim2 {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (hS : ∀ i, (𝒢 i).OnlySpeciations) (hb : ∀ i, Function.Surjective (𝒢 i).label)
    {𝒳 : Finset (Finset (Finset X))} (T : Finset (Finset X)) :
    IsProOutput 𝒢 𝒳 T ↔ Astral.IsAstralOutput (fun i => (𝒢 i).speciesTree) 𝒳 T := by
  -- on a binary tree with clusters in `X*`, both weights are given by the score of its unrooted tree
  have hw : ∀ R', IsBinaryClusterTree (Astral.sides 𝒳) univ R' →
      clusterTreeWeight (wPro 𝒢) R' = Astral.score (fun i => (𝒢 i).speciesTree) (unroot R') ∧
      treeWeight (Astral.geneWeight fun i => (𝒢 i).speciesTree) R' =
        2 * Astral.score (fun i => (𝒢 i).speciesTree) (unroot R') := fun R' hR' =>
    ⟨by rw [dpTreeWeight_eq_plScore 𝒢 h𝒢 hR', plScore_eq_score 𝒢 h𝒢 hS hb hR'.isBinaryTree_unroot],
      (hR'.two_mul_quartetSupport _).symm⟩
  -- so the two recursions have the same results of backtracking
  have key : ∀ R, IsClusterTraceback (wPro 𝒢) (Astral.sides 𝒳) univ R ↔
      IsTraceback (Astral.geneWeight fun i => (𝒢 i).speciesTree) (Astral.sides 𝒳) univ R := by
    intro R
    rw [isDPTraceback_iff (wPro_comm 𝒢), claim2_isTraceback_iff]
    refine and_congr_right fun hR => forall₂_congr fun R' hR' => ?_
    rw [(hw R' hR').1, (hw R hR).1, (hw R' hR').2, (hw R hR).2]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, (key R).1 hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, (key R).2 hR, rfl⟩

end AstralPro
