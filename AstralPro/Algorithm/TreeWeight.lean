module

public import AstralPro.Algorithm.DP
public import AstralPro.Score.Lemmas
import Astral.Approach.Recursion

/-!
# The weight of a rooted tree in ASTRAL-Pro's recursion

On a binary rooted tree `R` on all the species, the weight that the recursion with `w_pro` gives `R`
is the sum of `w_pro` over the nodes of its unrooted tree: the root contributes
`w_pro(A | S \ A | ∅) = 0`, a leaf nothing, and every other node `U` of `R` with two species or more
is the node of the unrooted tree with parts the two children of `U` and `S \ U`
(`dpTreeWeight_eq_sum_vertices`). For tagged gene trees this sum is the per-locus quartet score
of the unrooted tree, by Lemma 4 (`dpTreeWeight_eq_plScore`).

The results of backtracking are exactly the binary trees with clusters in `𝒞` of largest weight
(`isDPTraceback_iff`, from `clusterValue_spec` and `isClusterTraceback_of_eq`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- `w_pro` is symmetric in its first two parts. -/
theorem wPro_comm {k : ℕ} (𝒢 : Fin k → GeneTree X) (A B C : Finset X) :
    wPro 𝒢 A B C = wPro 𝒢 B A C := by
  have h := wPro_perm 𝒢 ![A, B, C] (Equiv.swap 0 1)
  simp at h
  exact h.symm

omit [Fintype X] in
/-- `QI_pro(P, M)` vanishes when the third part of `P` is empty: each of its terms has a factor
`I_{i3}`, or the factor `C(I_{13}, 2)`. -/
theorem qiPro_empty (P₁ P₂ M₁ M₂ M₃ : Finset X) : qiPro P₁ P₂ ∅ M₁ M₂ M₃ = 0 := by
  unfold qiPro
  simp only
  rw [sum_eq_zero fun σ _ => ?_, sum_eq_zero fun σ _ => ?_, add_zero]
  all_goals
    obtain ⟨j, hj⟩ : ∃ j, σ j = 2 := ⟨σ.symm 2, σ.apply_symm_apply 2⟩
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl <;> simp [hj]

omit [Fintype X] in
/-- `w_pro(P₁ | P₂ | ∅) = 0`. -/
theorem wPro_empty {k : ℕ} (𝒢 : Fin k → GeneTree X) (A B : Finset X) :
    wPro 𝒢 A B ∅ = 0 := by
  unfold wPro GeneTree.qiProNode
  simp [qiPro_empty]

/-- A node `U` of a binary rooted tree on all the species, other than the root, with two species or
more: its weight with `w_pro` is `w_pro` of its node in the unrooted tree, whose parts are the two
children of `U` and `S \ U`. -/
theorem dpNodeWeight_eq_wProNode {k : ℕ} (𝒢 : Fin k → GeneTree X)
    {R : Finset (Finset X)} (hH : IsHierarchy R)
    (hbin : ∀ A ∈ R, 2 ≤ #A → #(childClusters R A) = 2) {U : Finset X} (hU : U ∈ R)
    (h2 : 2 ≤ #U) :
    clusterNodeWeight (wPro 𝒢) R U = wProNode 𝒢 (insert Uᶜ (childClusters R U)) := by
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
  unfold clusterNodeWeight
  rw [hch, sum_pair hAB, insert_comm Uᶜ A {B}, pair_comm Uᶜ B, wProNode_eq 𝒢 hAB hAc hBc]
  subst hcov
  rw [union_sdiff_cancel_left hd, union_sdiff_cancel_right hd, wPro_comm 𝒢 B A]
  ring

/-- On a binary rooted tree `R` on all the species, the weight that the recursion gives `R` with
`w_pro` is the sum of `w_pro` over the nodes of its unrooted tree. The root contributes
`w_pro(A | S \ A | ∅) = 0`, a leaf nothing, and every other node `U` of `R` with two species or more
is the node of the unrooted tree with parts the two children of `U` and `S \ U`. -/
theorem dpTreeWeight_eq_sum_vertices {k : ℕ} (𝒢 : Fin k → GeneTree X)
    {𝒞 R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 univ R) :
    clusterTreeWeight (wPro 𝒢) R = ∑ P ∈ Astral.vertices (unroot R), wProNode 𝒢 P := by
  classical
  have hH := hR.isHierarchy
  have hbin := hR.binary
  have hroot : clusterNodeWeight (wPro 𝒢) R univ = 0 := by
    unfold clusterNodeWeight
    rw [compl_univ, sum_eq_zero fun A _ => wPro_empty 𝒢 _ _, zero_div]
  have hleaf : ∀ U ∈ R.erase univ, clusterNodeWeight (wPro 𝒢) R U ≠ 0 → 2 ≤ #U := by
    intro U hU hne
    by_contra h2
    apply hne
    have hc : childClusters R U = ∅ := by
      refine eq_empty_of_forall_notMem fun V hV => ?_
      obtain ⟨hVR, hVU, -⟩ := mem_childClusters.1 hV
      have h1 := card_lt_card hVU
      have h0 := card_pos.2 (hH.2.2.1 V hVR)
      omega
    unfold clusterNodeWeight
    rw [hc, sum_empty, zero_div]
  unfold clusterTreeWeight
  rw [← add_sum_erase R _ hR.self_mem, hroot, zero_add, ← sum_filter_of_ne hleaf]
  refine sum_bij (fun U _ => insert Uᶜ (childClusters R U)) ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨hU', h2⟩ := mem_filter.1 hU
    obtain ⟨hUu, hUR⟩ := mem_erase.1 hU'
    exact mem_filter.2 ⟨mem_univ _, hH.isVertexPartition_insert_compl hUR hUu h2⟩
  · -- a node other than the root is determined by its partition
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
    exact dpNodeWeight_eq_wProNode 𝒢 hH hbin (mem_erase.1 hU').2 h2

/-- **The weight of a tree in ASTRAL-Pro's recursion.** For tagged gene trees, the weight that the
recursion with `w_pro` gives a binary rooted tree `R` on all the species is the per-locus quartet
score of its unrooted tree, by Lemma 4. -/
theorem dpTreeWeight_eq_plScore {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {𝒞 R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 univ R) :
    clusterTreeWeight (wPro 𝒢) R = plScore 𝒢 (unroot R) := by
  rw [lemma4 𝒢 h𝒢 hR.isBinaryTree_unroot, dpTreeWeight_eq_sum_vertices 𝒢 hR]

/-- What backtracking produces is a binary tree with clusters in `𝒞`. -/
theorem isBinaryClusterTree_of_isDPTraceback {W : Finset X → Finset X → Finset X → ℝ}
    {𝒞 : Finset (Finset X)} {C : Finset X} {R : Finset (Finset X)}
    (h : IsClusterTraceback W 𝒞 C R) : IsBinaryClusterTree 𝒞 C R := by
  induction h with
  | leaf x => exact .leaf x
  | @node C A R₁ R₂ hA _ _ ih₁ ih₂ =>
    obtain ⟨hA𝒞, -, hAC, hcompl⟩ := mem_filter.1 (mem_filter.1 hA).1
    have htree := IsBinaryClusterTree.node hA𝒞 hcompl disjoint_sdiff ih₁ ih₂
    rwa [union_sdiff_of_subset hAC.subset] at htree

/-- The results of backtracking in the recursion with a weight `W` symmetric in its first two parts
are exactly the binary trees with clusters in `𝒞` of largest weight. -/
theorem isDPTraceback_iff {W : Finset X → Finset X → Finset X → ℝ}
    (hW : ∀ A B C, W A B C = W B A C) {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} :
    IsClusterTraceback W 𝒞 C R ↔ IsBinaryClusterTree 𝒞 C R ∧
      ∀ R', IsBinaryClusterTree 𝒞 C R' → clusterTreeWeight W R' ≤ clusterTreeWeight W R := by
  constructor
  · intro h
    obtain ⟨-, hspec⟩ := clusterValue_spec hW ⟨R, isBinaryClusterTree_of_isDPTraceback h⟩
    obtain ⟨hR, -, hmax⟩ := hspec R h
    exact ⟨hR, hmax⟩
  · rintro ⟨hR, hmax⟩
    obtain ⟨⟨R₀, h₀⟩, hspec⟩ := clusterValue_spec hW ⟨R, hR⟩
    obtain ⟨hR₀, hval, hmax₀⟩ := hspec R₀ h₀
    have he : clusterTreeWeight W R = clusterTreeWeight W R₀ :=
      le_antisymm (hmax₀ R hR) (hmax R₀ hR₀)
    exact isClusterTraceback_of_eq hW hR (by rw [hval, he])

end AstralPro
