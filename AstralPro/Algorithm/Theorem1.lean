module

public import AstralPro.Algorithm.DP
public import AstralPro.Score.Lemmas
public import Astral.Approach.MQSST
import Astral.Approach.Recursion

/-!
# Theorem 1: ASTRAL-Pro solves the MLQST problem

Zhang et al. 2020, "ASTRAL-Pro Algorithm", Theorem 1: the dynamic program of ASTRAL with ASTRAL's
weight `W` replaced by `w_pro` solves the MLQST problem exactly when `X = 2^S`; with a set `X` of
bipartitions, it solves the problem restricted to `X` ("Results", "ASTRAL-Pro").

ASTRAL-Pro returns the unrooted tree of a tree that backtracking produces from all the species, under
any rule for breaking ties (`IsProOutput`), as ASTRAL does (`Astral.IsAstralOutput`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An output of ASTRAL-Pro on the gene trees `𝒢` with the bipartitions `𝒳`: the unrooted tree of a
tree that backtracking produces from the recursion with the weight `w_pro` over the allowed clusters
`X*`, for some rule for breaking ties. -/
def IsProOutput {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  ∃ R, IsDPTraceback (wPro 𝒢) (Astral.sides 𝒳) univ R ∧ T = unroot R

/-- ASTRAL-Pro returns `T`: it returns a tree, and every tree it can return is `T`, whatever the rule
for breaking ties. -/
def ProReturns {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  (∃ T', IsProOutput 𝒢 𝒳 T') ∧ ∀ T', IsProOutput 𝒢 𝒳 T' → T' = T

/-! ### The weights `w_pro` on a rooted tree -/

omit [Fintype X] in
/-- `w_pro` is symmetric in its first two parts. -/
private theorem dp_wPro_comm {k : ℕ} (𝒢 : Fin k → GeneTree X) (A B C : Finset X) :
    wPro 𝒢 A B C = wPro 𝒢 B A C := by
  have h := wPro_perm 𝒢 ![A, B, C] (Equiv.swap 0 1)
  simp at h
  exact h.symm

omit [Fintype X] in
/-- `QI_pro(P, M)` vanishes when the third part of `P` is empty: each of its terms has a factor
`I_{i3}`, or the factor `C(I_{13}, 2)`. -/
private theorem dp_qiPro_empty (P₁ P₂ M₁ M₂ M₃ : Finset X) : qiPro P₁ P₂ ∅ M₁ M₂ M₃ = 0 := by
  unfold qiPro
  simp only
  rw [sum_eq_zero fun σ _ => ?_, sum_eq_zero fun σ _ => ?_, add_zero]
  all_goals
    obtain ⟨j, hj⟩ : ∃ j, σ j = 2 := ⟨σ.symm 2, σ.apply_symm_apply 2⟩
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl <;> simp [hj]

omit [Fintype X] in
/-- `w_pro(P₁ | P₂ | ∅) = 0`. -/
private theorem dp_wPro_empty {k : ℕ} (𝒢 : Fin k → GeneTree X) (A B : Finset X) :
    wPro 𝒢 A B ∅ = 0 := by
  unfold wPro GeneTree.qiProNode
  simp [dp_qiPro_empty]

/-- A node `U` of a binary rooted tree on all the species, other than the root, with two species or
more: its weight with `w_pro` is `w_pro` of its node in the unrooted tree, whose parts are the two
children of `U` and `S \ U`. -/
private theorem dp_nodeWeight_eq_wProNode {k : ℕ} (𝒢 : Fin k → GeneTree X)
    {R : Finset (Finset X)} (hH : IsHierarchy R)
    (hbin : ∀ A ∈ R, 2 ≤ #A → #(childClusters R A) = 2) {U : Finset X} (hU : U ∈ R)
    (h2 : 2 ≤ #U) : dpNodeWeight (wPro 𝒢) R U = wProNode 𝒢 (insert Uᶜ (childClusters R U)) := by
  obtain ⟨A, B, hAB, hch⟩ := card_eq_two.1 (hbin U hU h2)
  have hA : A ∈ childClusters R U := hch ▸ mem_insert_self _ _
  have hB : B ∈ childClusters R U := hch ▸ by simp
  have hd := hH.disjoint_of_mem_childClusters hA hB hAB
  have hcov : A ∪ B = U := by
    have := hH.sup_childClusters h2
    rw [hch] at this
    simpa using this
  have hAU := (mem_childClusters.1 hA).2.1
  have hBU := (mem_childClusters.1 hB).2.1
  obtain ⟨a, ha⟩ := hH.2.2.1 A (mem_childClusters.1 hA).1
  obtain ⟨b, hb⟩ := hH.2.2.1 B (mem_childClusters.1 hB).1
  have hAc : A ≠ Uᶜ := fun e => mem_compl.1 (e ▸ ha) (hAU.subset ha)
  have hBc : B ≠ Uᶜ := fun e => mem_compl.1 (e ▸ hb) (hBU.subset hb)
  unfold dpNodeWeight
  rw [hch, sum_pair hAB, insert_comm Uᶜ A {B}, pair_comm Uᶜ B, wProNode_eq 𝒢 hAB hAc hBc]
  subst hcov
  rw [union_sdiff_cancel_left hd, union_sdiff_cancel_right hd, dp_wPro_comm 𝒢 B A]
  ring

/-- The bridge between the dynamic program and Lemma 4. On a binary rooted tree `R` on all the
species, the weight that the recursion gives `R` with `w_pro` is the sum of `w_pro` over the nodes of
its unrooted tree. The root contributes `w_pro(A | S \ A | ∅) = 0`, a leaf nothing, and every other
node `U` of `R` with two species or more is the node of the unrooted tree with parts the two children
of `U` and `S \ U`. -/
private theorem dp_treeWeight_eq_sum_vertices {k : ℕ} (𝒢 : Fin k → GeneTree X)
    {𝒞 R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 univ R) :
    dpTreeWeight (wPro 𝒢) R = ∑ P ∈ Astral.vertices (unroot R), wProNode 𝒢 P := by
  classical
  have hH := hR.isHierarchy
  have hbin := hR.binary
  have hroot : dpNodeWeight (wPro 𝒢) R univ = 0 := by
    unfold dpNodeWeight
    rw [compl_univ, sum_eq_zero fun A _ => dp_wPro_empty 𝒢 _ _, zero_div]
  have hleaf : ∀ U ∈ R.erase univ, dpNodeWeight (wPro 𝒢) R U ≠ 0 → 2 ≤ #U := by
    intro U hU hne
    by_contra h2
    apply hne
    have hc : childClusters R U = ∅ := by
      refine eq_empty_of_forall_notMem fun V hV => ?_
      obtain ⟨hVR, hVU, -⟩ := mem_childClusters.1 hV
      have h1 := card_lt_card hVU
      have h0 := card_pos.2 (hH.2.2.1 V hVR)
      omega
    unfold dpNodeWeight
    rw [hc, sum_empty, zero_div]
  unfold dpTreeWeight
  rw [← add_sum_erase R _ hR.self_mem, hroot, zero_add, ← sum_filter_of_ne hleaf]
  refine sum_bij (fun U _ => insert Uᶜ (childClusters R U)) ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨hU', h2⟩ := mem_filter.1 hU
    obtain ⟨hUu, hUR⟩ := mem_erase.1 hU'
    exact mem_filter.2 ⟨mem_univ _, hH.isVertexPartition_insert_compl hUR hUu h2⟩
  · -- a node is determined by its partition
    intro U hU V hV e
    obtain ⟨hUu, hUR⟩ := mem_erase.1 (mem_filter.1 hU).1
    obtain ⟨hVu, hVR⟩ := mem_erase.1 (mem_filter.1 hV).1
    have hUc : Uᶜ ∈ insert Vᶜ (childClusters R V) := e ▸ mem_insert_self _ _
    have hVc : Vᶜ ∈ insert Uᶜ (childClusters R U) := e.symm ▸ mem_insert_self _ _
    rcases mem_insert.1 hUc with h | h
    · exact compl_injective h
    rcases mem_insert.1 hVc with h' | h'
    · exact (compl_injective h').symm
    -- `Uᶜ ⊂ V` and `Vᶜ ⊂ U` cannot both hold for two clusters other than the root
    have hUV := (mem_childClusters.1 h).2.1
    have hVU := (mem_childClusters.1 h').2.1
    exfalso
    rcases hH.2.2.2 U hUR V hVR with hs | hs | hs
    · refine hVu (eq_univ_iff_forall.2 fun x => ?_)
      by_cases hx : x ∈ U
      · exact hs hx
      · exact hUV.subset (mem_compl.2 hx)
    · refine hUu (eq_univ_iff_forall.2 fun x => ?_)
      by_cases hx : x ∈ V
      · exact hs hx
      · exact hVU.subset (mem_compl.2 hx)
    · have hVsub : V ⊆ Uᶜ := fun x hx => mem_compl.2 fun hxU => disjoint_left.1 hs hxU hx
      exact ssubset_irrefl V (Finset.ssubset_of_subset_of_ssubset hVsub hUV)
  · intro P hP
    obtain ⟨K, hK, hKu, hK2, rfl⟩ := Astral.exists_eq_insert_compl hH hbin (mem_filter.1 hP).2
    exact ⟨K, mem_filter.2 ⟨mem_erase.2 ⟨hKu, hK⟩, hK2⟩, rfl⟩
  · intro U hU
    obtain ⟨hU', h2⟩ := mem_filter.1 hU
    exact dp_nodeWeight_eq_wProNode 𝒢 hH hbin (mem_erase.1 hU').2 h2

/-- By Lemma 4, the per-locus quartet score of the unrooted tree of a binary rooted tree `R` on all
the species is the weight that the recursion with `w_pro` gives `R`. -/
private theorem dp_plScore_eq {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {𝒞 R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 univ R) :
    (plScore 𝒢 (unroot R) : ℝ) = dpTreeWeight (wPro 𝒢) R := by
  rw [lemma4 𝒢 h𝒢 hR.isBinaryTree_unroot, dp_treeWeight_eq_sum_vertices 𝒢 hR]

/-! ### Refinements -/

/-- Every unrooted tree has a binary refinement: a largest tree containing it is binary, since a tree
that is not binary has a proper refinement. -/
private theorem dp_exists_binary_refinement {T : Finset (Finset X)} (hT : IsUnrootedTree T) :
    ∃ T', IsBinaryTree T' ∧ T ⊆ T' := by
  classical
  have hS : (univ.filter fun R : Finset (Finset X) => IsUnrootedTree R ∧ T ⊆ R).Nonempty :=
    ⟨T, mem_filter.2 ⟨mem_univ _, hT, Subset.rfl⟩⟩
  obtain ⟨R, hR, hmax⟩ := exists_max_image _ card hS
  obtain ⟨-, hRu, hTR⟩ := mem_filter.1 hR
  refine ⟨R, ?_, hTR⟩
  by_contra hnb
  obtain ⟨R', hR', hRR'⟩ := exists_ssubset_of_not_isBinaryTree hRu hnb
  have := hmax R' (mem_filter.2 ⟨mem_univ _, hR', hTR.trans hRR'.subset⟩)
  exact absurd (card_lt_card hRR') (not_lt.2 this)

/-- On four species `s` that a side `A` of the tree `T` splits two and two, a refinement `T'` of `T`
induces the same tree as `T`: a side of `T'` cuts `s` as a side of `T` does. -/
private theorem dp_speciesSides_eq {T T' : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hT' : IsUnrootedTree T') (hsub : T ⊆ T') {s : Finset X} (hs : #s = 4) {A : Finset X}
    (hA : A ∈ T) (hA2 : #(A ∩ s) = 2) : speciesSides T' s = speciesSides T s := by
  have hX : 2 ≤ Fintype.card X := by
    have := card_le_univ s
    omega
  have hSF := hT.isSplitFamily hX
  -- a side `B` cutting `s` has the trace on `s` of a side `C` of `T`
  have mk : ∀ {B C : Finset X}, C ∈ T → C ∩ s = B ∩ s → (B ∩ s).Nonempty → (s \ B).Nonempty →
      B ∩ s ∈ speciesSides T s := by
    intro B C hC he hne hne'
    refine mem_image.2 ⟨C, mem_filter.2 ⟨hC, he ▸ hne, ?_⟩, he⟩
    rw [← sdiff_inter_self_right s C, he, sdiff_inter_self_right s B]
    exact hne'
  refine Subset.antisymm ?_ (image_subset_image fun B hB =>
    mem_filter.2 ⟨hsub (mem_filter.1 hB).1, (mem_filter.1 hB).2⟩)
  intro D hD
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hD
  obtain ⟨hBT', hne, hne'⟩ := mem_filter.1 hB
  have hcard : #(B ∩ s) + #(s \ B) = 4 := by
    rw [← hs, inter_comm]
    exact card_inter_add_card_sdiff s B
  have h1 := card_pos.2 hne
  have h1' := card_pos.2 hne'
  -- the complement of `A` holds the other two species of `s`
  have hAc2 : #(Aᶜ ∩ s) = 2 := by
    have e : Aᶜ ∩ s = s \ (A ∩ s) := by
      ext y
      simp only [mem_inter, mem_compl, mem_sdiff]
      tauto
    rw [e, card_sdiff_of_subset inter_subset_right, hs, hA2]
  rcases (by omega : #(B ∩ s) = 1 ∨ #(B ∩ s) = 2 ∨ #(B ∩ s) = 3) with h | h | h
  · -- one species: the trace of a pendant edge
    obtain ⟨x, hx⟩ := card_eq_one.1 h
    have hxs : x ∈ s := (mem_inter.1 (hx ▸ mem_singleton_self x : x ∈ B ∩ s)).2
    exact mk (hSF.singleton_mem x) (by rw [hx]; exact singleton_inter_of_mem hxs) hne hne'
  · -- two species: `B` is compatible with `A`, so it cuts `s` as `A` or its complement does
    rcases hT'.compatible (hsub hA) hBT' with h' | h' | h' | h'
    · exact mk hA (eq_of_subset_of_card_le (inter_subset_inter_right h') (by omega)) hne hne'
    · exact mk hA (eq_of_subset_of_card_le (inter_subset_inter_right h') (by omega)).symm hne hne'
    · have hsub' : B ∩ s ⊆ Aᶜ ∩ s := inter_subset_inter_right fun y hy =>
        mem_compl.2 fun hyA => disjoint_left.1 h' hyA hy
      exact mk (hSF.compl_mem A hA) (eq_of_subset_of_card_le hsub' (by omega)).symm hne hne'
    · have hsub' : Aᶜ ∩ s ⊆ B ∩ s := inter_subset_inter_right fun y hy => by
        have : y ∈ A ∪ B := h' ▸ mem_univ y
        exact (mem_union.1 this).resolve_left (mem_compl.1 hy)
      exact mk (hSF.compl_mem A hA) (eq_of_subset_of_card_le hsub' (by omega)) hne hne'
  · -- three species: the trace of the complement of a pendant edge
    obtain ⟨x, hx⟩ := card_eq_one.1 (show #(s \ B) = 1 by omega)
    refine mk (hSF.compl_mem _ (hSF.singleton_mem x)) ?_ hne hne'
    ext y
    simp only [mem_inter, mem_compl, mem_singleton]
    constructor
    · rintro ⟨hyx, hys⟩
      refine ⟨?_, hys⟩
      by_contra hyB
      exact hyx (mem_singleton.1 (hx ▸ mem_sdiff.2 ⟨hys, hyB⟩))
    · rintro ⟨hyB, hys⟩
      refine ⟨fun e => ?_, hys⟩
      have : y ∈ s \ B := hx ▸ mem_singleton.2 e
      exact (mem_sdiff.1 this).2 hyB

/-- A refinement of a tree matches every SQ that the tree matches: the tree that `G` induces on an SQ
is resolved (`GeneTree.topologies`), so the tree matching it splits its four species two and two. -/
private theorem dp_matches_of_subset {G : GeneTree X} (hG : G.IsTagged) {T T' : Finset (Finset X)}
    (hT : IsUnrootedTree T) (hT' : IsUnrootedTree T') (hsub : T ⊆ T') {Q : Finset (Fin G.m)}
    (hQ : G.IsSQ Q) (hM : G.Matches T Q) : G.Matches T' Q := by
  obtain ⟨hQ4, hs4, -⟩ := hQ
  -- a node of `G` holds exactly two genes `a`, `b` of `Q`
  obtain ⟨a, b, ⟨c, d, hQe⟩, hab⟩ : ∃ a b, (∃ c d, Q = {a, b, c, d}) ∧
      ({a, b} : Finset (Fin G.m)) ∈ G.restrict Q := by
    rcases GeneTree.topologies hG hQ4 with ⟨-, a, b, c, d, hQe, hr⟩ | ⟨-, a, b, c, d, hQe, hr⟩
    · exact ⟨a, b, ⟨c, d, hQe⟩, by rw [hr]; simp⟩
    · exact ⟨a, b, ⟨c, d, hQe⟩, by rw [hr]; simp⟩
  have hab' : a ≠ b := by
    rintro rfl
    have hsub' : Q ⊆ {a, c, d} := by
      rw [hQe]
      intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      tauto
    have := (card_le_card hsub').trans card_le_three
    omega
  obtain ⟨C, hCf, hCe⟩ := mem_image.1 hab
  have hC := (mem_filter.1 hCf).1
  have hCQ : #(C ∩ Q) = 2 := by rw [hCe, card_pair hab']
  -- the genes of `Q` are in four different species
  have hinj : Set.InjOn G.label Q := card_image_iff.1 (hs4.trans hQ4.symm)
  have hsp : #(G.species (C ∩ Q)) = 2 := by
    unfold GeneTree.species
    rw [card_image_of_injOn (hinj.mono (coe_subset.2 inter_subset_right)), hCQ]
  have hmem : G.species (C ∩ Q) ∈ G.geneSides Q := by
    refine mem_union_left _ (mem_image.2 ⟨C, mem_filter.2 ⟨hC, card_pos.1 (by omega), ?_⟩, rfl⟩)
    intro hQC
    rw [inter_eq_right.2 hQC] at hCQ
    omega
  unfold GeneTree.Matches at hM ⊢
  rw [hM] at hmem
  obtain ⟨A, hAf, hAe⟩ := mem_image.1 hmem
  rw [dp_speciesSides_eq hT hT' hsub hs4 (mem_filter.1 hAf).1 (by rw [hAe]; exact hsp)]
  exact hM

/-- The per-locus quartet score does not decrease under refinement. -/
private theorem dp_plScore_le_of_subset {k : ℕ} (𝒢 : Fin k → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) {T T' : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hT' : IsUnrootedTree T') (hsub : T ⊆ T') : plScore 𝒢 T ≤ plScore 𝒢 T' := by
  unfold plScore GeneTree.plScore
  refine sum_le_sum fun i _ => card_le_card (image_subset_image fun Q hQ => ?_)
  obtain ⟨hQs, hM⟩ := mem_filter.1 hQ
  exact mem_filter.2 ⟨hQs, dp_matches_of_subset (h𝒢 i) hT hT' hsub (mem_filter.1 hQs).2 hM⟩

/-! ### Theorem 1 -/

/-- The argument of Theorem 1, for any set `𝒳` of bipartitions from which some binary tree draws its
bipartitions. By Lemma 4, the per-locus quartet score of a binary tree drawing its bipartitions from
`𝒳` is the weight that the recursion with `w_pro` gives each of its rootings, and these rootings are
the binary rooted trees with clusters in `X*`; the recursion maximizes this weight
(`dpValue_spec`). -/
private theorem dp_isMLQSTOptimalIn {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, Astral.IsBipartition b)
    (hfeas : ∃ T, IsBinaryTree T ∧ Astral.DrawsFrom T 𝒳) :
    (∃ T, IsProOutput 𝒢 𝒳 T) ∧ ∀ T, IsProOutput 𝒢 𝒳 T → IsMLQSTOptimalIn 𝒢 𝒳 T := by
  have h𝒞 : ∀ A ∈ Astral.sides 𝒳, Aᶜ ∈ Astral.sides 𝒳 := fun A hA => Astral.compl_mem_sides h𝒳 hA
  -- the search space is nonempty: a rooting of a feasible tree has its clusters in `X*`
  obtain ⟨T₀, hT₀, hd₀⟩ := hfeas
  obtain ⟨H₀, hH₀, -⟩ :=
    hT₀.exists_isBinaryClusterTree ((Astral.drawsFrom_iff_subset_sides h𝒳).1 hd₀)
  obtain ⟨⟨R₀, hR₀⟩, hspec⟩ := dpValue_spec (dp_wPro_comm 𝒢) ⟨H₀, hH₀⟩
  refine ⟨⟨_, R₀, hR₀, rfl⟩, ?_⟩
  rintro T ⟨R, hR, rfl⟩
  obtain ⟨hRt, -, hmax⟩ := hspec R hR
  refine ⟨hRt.isBinaryTree_unroot, (Astral.drawsFrom_iff_subset_sides h𝒳).2 (hRt.unroot_subset h𝒞),
    fun T' hT' hd' => ?_⟩
  -- by Lemma 4, the score of a binary tree is the weight of its rootings with clusters in `X*`,
  -- which the recursion maximizes
  obtain ⟨H, hH, rfl⟩ := hT'.exists_isBinaryClusterTree ((Astral.drawsFrom_iff_subset_sides h𝒳).1 hd')
  have hle : (plScore 𝒢 (unroot H) : ℝ) ≤ plScore 𝒢 (unroot R) := by
    rw [dp_plScore_eq 𝒢 h𝒢 hH, dp_plScore_eq 𝒢 h𝒢 hRt]
    exact hmax H hH
  exact_mod_cast hle

/-- **Theorem 1** (`thm1`). With all the bipartitions of the species (`X = 2^S`), ASTRAL-Pro returns
a tree, and every tree it can return, whatever the rule for breaking ties, is an optimal solution of
the MLQST problem. -/
theorem theorem1 [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged) :
    (∃ T, IsProOutput 𝒢 Astral.allBipartitions T) ∧
      ∀ T, IsProOutput 𝒢 Astral.allBipartitions T → IsMLQSTOptimal 𝒢 T := by
  -- a binary tree exists: a caterpillar, splitting off one species at a time
  obtain ⟨R, hR⟩ := Astral.exists_isBinaryClusterTree
    (𝒞 := Astral.sides (Astral.allBipartitions (X := X))) (univ_nonempty (α := X))
    fun D hD hDu => by
      obtain ⟨y, -, hy⟩ := exists_of_ssubset hDu
      exact mem_biUnion.2 ⟨Astral.bipartition D, mem_image.2 ⟨D, mem_filter.2
        ⟨mem_univ D, hD, ⟨y, mem_compl.2 hy⟩⟩, rfl⟩, by simp [Astral.bipartition]⟩
  obtain ⟨hex, hopt⟩ := dp_isMLQSTOptimalIn 𝒢 h𝒢 Astral.isBipartition_of_mem_allBipartitions
    ⟨_, hR.isBinaryTree_unroot,
      Astral.drawsFrom_allBipartitions hR.isBinaryTree_unroot.isUnrootedTree⟩
  refine ⟨hex, fun T hT => ⟨(hopt T hT).isBinaryTree, fun T' hT' => ?_⟩⟩
  exact (hopt T hT).le T' hT' (Astral.drawsFrom_allBipartitions hT'.isUnrootedTree)

/-- **ASTRAL-Pro on a set of bipartitions** (`res:restricted`). If some binary tree draws its
bipartitions from `𝒳`, ASTRAL-Pro returns a tree, and every tree it can return is an optimal solution
of the MLQST problem restricted to `𝒳`. -/
theorem theorem1_restricted {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, Astral.IsBipartition b)
    (hfeas : ∃ T, IsBinaryTree T ∧ Astral.DrawsFrom T 𝒳) :
    (∃ T, IsProOutput 𝒢 𝒳 T) ∧ ∀ T, IsProOutput 𝒢 𝒳 T → IsMLQSTOptimalIn 𝒢 𝒳 T :=
  dp_isMLQSTOptimalIn 𝒢 h𝒢 h𝒳 hfeas

/-- **Theorem 1, over all trees** (`thm1:all-trees`, Definition 6 read over all unrooted trees). The trees that
ASTRAL-Pro returns with all bipartitions score at least as much as every unrooted tree on the
species, binary or not. -/
theorem theorem1_all_trees [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) {T : Finset (Finset X)}
    (hT : IsProOutput 𝒢 Astral.allBipartitions T) {T' : Finset (Finset X)} (hT' : IsUnrootedTree T') :
    plScore 𝒢 T' ≤ plScore 𝒢 T := by
  obtain ⟨T'', hT'', hsub⟩ := dp_exists_binary_refinement hT'
  exact (dp_plScore_le_of_subset 𝒢 h𝒢 hT' hT''.isUnrootedTree hsub).trans
    (((theorem1 𝒢 h𝒢).2 T hT).le T'' hT'')

end AstralPro
