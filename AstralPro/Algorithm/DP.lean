module

public import Phylogenetics.Tree.AstralDP

/-!
# ASTRAL's dynamic program with any weight of tripartitions

Mirarab et al. 2014, Section 2, recursion (2) of Zhang et al. 2020: for a set `𝒞` of allowed
clusters,
`V(A) = max_{(A', A \ A') ∈ Y} V(A') + V(A \ A') + W(A' | A \ A' | S \ A)`, `V({a}) = 0`,
and backtracking from `V(S)` gives the output tree. Zhang et al. replace ASTRAL's weight `W` by
`w_pro`, which is not a sum of weights of quartet trees, so the recursion is stated here for any
weight `W` of ordered tripartitions, symmetric in its first two parts. `Phylogenetics.astralValue`
is the case `W = tripartitionWeight w`.

The binary rooted trees with clusters in `𝒞` (`Phylogenetics.IsBinaryClusterTree`) and the allowed
splits (`Phylogenetics.astralSplits`) are those of `Phylogenetics.Tree.AstralDP`.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The recursion (2) with the weight `W` of tripartitions. The value `⊥` means that `C` has no
binary tree with clusters in `𝒞`. -/
def dpValue (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    WithBot ℝ :=
  if C.card = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      dpValue W 𝒞 A.1 + dpValue W 𝒞 (C \ A.1) + ((W A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_astralSplits A.2
  · exact card_sdiff_lt_of_mem_astralSplits A.2

/-- The allowed splits of `C` that attain the maximum of the recursion. -/
def dpOptimalSplits (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X))
    (C : Finset X) : Finset (Finset X) :=
  (astralSplits 𝒞 C).filter fun A =>
    dpValue W 𝒞 C = dpValue W 𝒞 A + dpValue W 𝒞 (C \ A) + ((W A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `R` is a tree that backtracking can produce from
`C`. -/
inductive IsDPTraceback (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X)) :
    Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsDPTraceback W 𝒞 {x} {{x}}
  | node {C A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ dpOptimalSplits W 𝒞 C)
      (h₁ : IsDPTraceback W 𝒞 A R₁) (h₂ : IsDPTraceback W 𝒞 (C \ A) R₂) :
      IsDPTraceback W 𝒞 C (insert C (R₁ ∪ R₂))

/-- The weight of the node `U` of a rooted binary tree `R`: `W(A | B | S \ U)` for its two children
`A`, `B`, averaged over their two orders (`0` on a leaf). -/
def dpNodeWeight (W : Finset X → Finset X → Finset X → ℝ) (R : Finset (Finset X)) (U : Finset X) :
    ℝ :=
  (∑ A ∈ childClusters R U, W A (U \ A) Uᶜ) / 2

/-- The total weight of a rooted tree: the sum of the weights of its nodes. -/
def dpTreeWeight (W : Finset X → Finset X → Finset X → ℝ) (R : Finset (Finset X)) : ℝ :=
  ∑ U ∈ R, dpNodeWeight W R U

variable {W : Finset X → Finset X → Finset X → ℝ} {𝒞 : Finset (Finset X)}

/-! ### The weight of a tree with two subtrees -/

private theorem dp_childClusters_eq_of_forall {R R' : Finset (Finset X)} {U : Finset X}
    (hR' : R' ⊆ R) (h : ∀ V ∈ R, V ⊂ U → V ∈ R') : childClusters R U = childClusters R' U := by
  ext V
  simp only [mem_childClusters]
  constructor
  · rintro ⟨hV, hVU, hmax⟩
    exact ⟨h V hV hVU, hVU, fun C hC => hmax C (hR' hC)⟩
  · rintro ⟨hV, hVU, hmax⟩
    exact ⟨hR' hV, hVU, fun C hC hVC hCU => hmax C (h C hC hCU) hVC hCU⟩

omit [Fintype X] in
private theorem dp_ssubset_union_left_of {A B : Finset X} (hB : B.Nonempty) (hAB : Disjoint A B) :
    A ⊂ A ∪ B := by
  obtain ⟨x, hx⟩ := hB
  exact (ssubset_iff_of_subset subset_union_left).2
    ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩

/-- Below a node of the left subtree, a tree and its left subtree have the same children. -/
private theorem dp_childClusters_insert_left {A B T : Finset X} {RA RB : Finset (Finset X)}
    (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B)
    (hT : A ⊆ T) {U : Finset X} (hU : U ∈ RA) :
    childClusters (insert T (RA ∪ RB)) U = childClusters RA U := by
  refine dp_childClusters_eq_of_forall
    (fun V hV => mem_insert_of_mem (mem_union_left _ hV)) fun V hV hVU => ?_
  have hUA := hRA.subset U hU
  rcases mem_insert.1 hV with rfl | hV
  · exact absurd (hVU.trans_subset hUA) (not_ssubset_of_subset hT)
  · rcases mem_union.1 hV with hV | hV
    · exact hV
    · obtain ⟨x, hx⟩ := hRB.nonempty V hV
      exact absurd (hRB.subset V hV hx) (disjoint_left.1 hAB (hUA (hVU.subset hx)))

/-- Below a node of the right subtree, a tree and its right subtree have the same children. -/
private theorem dp_childClusters_insert_right {A B T : Finset X} {RA RB : Finset (Finset X)}
    (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B)
    (hT : B ⊆ T) {U : Finset X} (hU : U ∈ RB) :
    childClusters (insert T (RA ∪ RB)) U = childClusters RB U := by
  rw [union_comm RA RB]
  exact dp_childClusters_insert_left hRB hRA hAB.symm hT hU

/-- The children of the root of a tree are the roots of its two subtrees. -/
private theorem dp_childClusters_node {A B : Finset X} {RA RB : Finset (Finset X)}
    (hRA : IsBinaryClusterTree 𝒞 A RA) (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B) :
    childClusters (insert (A ∪ B) (RA ∪ RB)) (A ∪ B) = {A, B} := by
  have hAne := hRA.nonempty A hRA.self_mem
  have hBne := hRB.nonempty B hRB.self_mem
  have hAT := dp_ssubset_union_left_of hBne hAB
  have hBT : B ⊂ A ∪ B := union_comm A B ▸ dp_ssubset_union_left_of hAne hAB.symm
  have hAm : A ∈ insert (A ∪ B) (RA ∪ RB) := mem_insert_of_mem (mem_union_left _ hRA.self_mem)
  have hBm : B ∈ insert (A ∪ B) (RA ∪ RB) := mem_insert_of_mem (mem_union_right _ hRB.self_mem)
  ext V
  rw [mem_childClusters]
  constructor
  · rintro ⟨hV, hVT, hmax⟩
    rcases mem_insert.1 hV with rfl | hV
    · exact absurd hVT (ssubset_irrefl _)
    · rcases mem_union.1 hV with hV | hV
      · have hVA : V = A := by
          by_contra hne
          exact hmax A hAm (ssubset_of_subset_of_ne (hRA.subset V hV) hne) hAT
        simp [hVA]
      · have hVB : V = B := by
          by_contra hne
          exact hmax B hBm (ssubset_of_subset_of_ne (hRB.subset V hV) hne) hBT
        simp [hVB]
  · intro hV
    rcases mem_insert.1 hV with rfl | hV
    · refine ⟨hAm, hAT, fun W hW hVW hWT => ?_⟩
      rcases mem_insert.1 hW with rfl | hW
      · exact ssubset_irrefl _ hWT
      · rcases mem_union.1 hW with hW | hW
        · exact not_subset_of_ssubset hVW (hRA.subset W hW)
        · obtain ⟨x, hx⟩ := hAne
          exact disjoint_left.1 hAB hx (hRB.subset W hW (hVW.subset hx))
    · rw [mem_singleton] at hV
      subst hV
      refine ⟨hBm, hBT, fun W hW hVW hWT => ?_⟩
      rcases mem_insert.1 hW with rfl | hW
      · exact ssubset_irrefl _ hWT
      · rcases mem_union.1 hW with hW | hW
        · obtain ⟨x, hx⟩ := hBne
          exact disjoint_left.1 hAB (hRA.subset W hW (hVW.subset hx)) hx
        · exact not_subset_of_ssubset hVW (hRB.subset W hW)

/-- The weight of a node depends only on its children. -/
private theorem dp_nodeWeight_congr {R R' : Finset (Finset X)} {U : Finset X}
    (h : childClusters R U = childClusters R' U) : dpNodeWeight W R U = dpNodeWeight W R' U := by
  unfold dpNodeWeight
  rw [h]

/-- At a node with the two children `A` and `B`, the average over the two orders of the children is
`W(A | B | S \ (A ∪ B))`, for a weight symmetric in its first two parts. -/
private theorem dp_nodeWeight_pair (hW : ∀ A B C, W A B C = W B A C) {R : Finset (Finset X)}
    {A B : Finset X} (hne : A ≠ B) (hAB : Disjoint A B) (h : childClusters R (A ∪ B) = {A, B}) :
    dpNodeWeight W R (A ∪ B) = W A B (A ∪ B)ᶜ := by
  unfold dpNodeWeight
  rw [h, sum_pair hne, union_sdiff_cancel_left hAB, union_sdiff_cancel_right hAB, hW B A]
  ring

/-- The weight of a tree with subtrees `RA` and `RB`: the summand of the recursion. -/
private theorem dp_treeWeight_node (hW : ∀ A B C, W A B C = W B A C) {A B : Finset X}
    {RA RB : Finset (Finset X)} (hRA : IsBinaryClusterTree 𝒞 A RA)
    (hRB : IsBinaryClusterTree 𝒞 B RB) (hAB : Disjoint A B) :
    dpTreeWeight W (insert (A ∪ B) (RA ∪ RB)) =
      dpTreeWeight W RA + dpTreeWeight W RB + W A B (A ∪ B)ᶜ := by
  have hAne := hRA.nonempty A hRA.self_mem
  have hBne := hRB.nonempty B hRB.self_mem
  have hnot : A ∪ B ∉ RA ∪ RB := by
    intro hm
    rcases mem_union.1 hm with hm | hm
    · exact not_subset_of_ssubset (dp_ssubset_union_left_of hBne hAB) (hRA.subset _ hm)
    · have hBT : B ⊂ A ∪ B := union_comm A B ▸ dp_ssubset_union_left_of hAne hAB.symm
      exact not_subset_of_ssubset hBT (hRB.subset _ hm)
  have hdisj : Disjoint RA RB := disjoint_left.2 fun U hUA hUB => by
    obtain ⟨x, hx⟩ := hRA.nonempty U hUA
    exact disjoint_left.1 hAB (hRA.subset U hUA hx) (hRB.subset U hUB hx)
  have hne : A ≠ B := by
    rintro rfl
    obtain ⟨x, hx⟩ := hAne
    exact disjoint_left.1 hAB hx hx
  unfold dpTreeWeight
  rw [sum_insert hnot, sum_union hdisj,
    dp_nodeWeight_pair hW hne hAB (dp_childClusters_node hRA hRB hAB),
    sum_congr rfl fun U hU => dp_nodeWeight_congr (W := W)
      (dp_childClusters_insert_left hRA hRB hAB subset_union_left hU),
    sum_congr rfl fun U hU => dp_nodeWeight_congr (W := W)
      (dp_childClusters_insert_right hRA hRB hAB subset_union_right hU)]
  ring

private theorem dp_treeWeight_leaf (x : X) : dpTreeWeight W {{x}} = 0 := by
  have hc : childClusters ({{x}} : Finset (Finset X)) {x} = ∅ := by
    ext V
    simp only [mem_childClusters, mem_singleton, notMem_empty, iff_false]
    rintro ⟨rfl, h, -⟩
    exact ssubset_irrefl _ h
  unfold dpTreeWeight dpNodeWeight
  rw [sum_singleton, hc, sum_empty, zero_div]

/-! ### The recursion -/

private theorem dp_value_of_card_eq_one {C : Finset X} (h : C.card = 1) : dpValue W 𝒞 C = 0 := by
  rw [dpValue, ite_eq_left h]

private theorem dp_value_of_card_ne_one {C : Finset X} (h : C.card ≠ 1) :
    dpValue W 𝒞 C = (astralSplits 𝒞 C).sup fun A =>
      dpValue W 𝒞 A + dpValue W 𝒞 (C \ A) + ((W A (C \ A) Cᶜ : ℝ) : WithBot ℝ) := by
  rw [dpValue, ite_eq_right h]
  exact sup_attach (astralSplits 𝒞 C) fun A =>
    dpValue W 𝒞 A + dpValue W 𝒞 (C \ A) + ((W A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- A binary tree on `C` with clusters in `𝒞` weighs at most the value of `C`. -/
private theorem dp_coe_treeWeight_le (hW : ∀ A B C, W A B C = W B A C) {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) :
    ((dpTreeWeight W R : ℝ) : WithBot ℝ) ≤ dpValue W 𝒞 C := by
  induction h with
  | leaf x =>
    rw [dp_treeWeight_leaf, dp_value_of_card_eq_one (card_singleton x)]
    exact le_rfl
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hcard : (A ∪ B).card ≠ 1 := by
      rw [card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hmem : A ∈ astralSplits 𝒞 (A ∪ B) :=
      mem_filter.2 ⟨hA, hAne, dp_ssubset_union_left_of hBne hAB, by rwa [hsd]⟩
    rw [dp_treeWeight_node hW hRA hRB hAB, dp_value_of_card_ne_one hcard]
    refine le_trans ?_ (le_sup hmem)
    simp only [hsd]
    rw [WithBot.coe_add, WithBot.coe_add]
    exact add_le_add (add_le_add ihA ihB) le_rfl

/-- What backtracking produces is a binary tree with clusters in `𝒞` whose weight is the value of
`C`. -/
private theorem dp_traceback_spec (hW : ∀ A B C, W A B C = W B A C) {C : Finset X}
    {R : Finset (Finset X)} (h : IsDPTraceback W 𝒞 C R) :
    IsBinaryClusterTree 𝒞 C R ∧ dpValue W 𝒞 C = ((dpTreeWeight W R : ℝ) : WithBot ℝ) := by
  induction h with
  | leaf x =>
    refine ⟨.leaf x, ?_⟩
    rw [dp_value_of_card_eq_one (card_singleton x), dp_treeWeight_leaf]
    rfl
  | @node C A R₁ R₂ hA _ _ ih₁ ih₂ =>
    obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
    obtain ⟨hA𝒞, -, hAC, hcompl⟩ := mem_filter.1 hsplit
    have hAB : Disjoint A (C \ A) := disjoint_sdiff
    have hCe : A ∪ (C \ A) = C := union_sdiff_of_subset hAC.subset
    have htree := IsBinaryClusterTree.node hA𝒞 hcompl hAB ih₁.1 ih₂.1
    have hw := dp_treeWeight_node hW ih₁.1 ih₂.1 hAB
    rw [hCe] at htree hw
    refine ⟨htree, ?_⟩
    rw [hval, ih₁.2, ih₂.2, hw, WithBot.coe_add, WithBot.coe_add]

/-- Backtracking can run from every `C` whose value is not `⊥`: at each step some allowed split
attains the maximum. -/
private theorem dp_exists_traceback {C : Finset X} (hC : dpValue W 𝒞 C ≠ ⊥) :
    ∃ R, IsDPTraceback W 𝒞 C R := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : C.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
      exact ⟨_, .leaf x⟩
    · have hsup := dp_value_of_card_ne_one (W := W) (𝒞 := 𝒞) h1
      have hne : (astralSplits 𝒞 C).Nonempty :=
        ne_empty_iff_nonempty.1 fun he => hC (by rw [hsup, he, sup_empty])
      obtain ⟨A, hA, hvalA⟩ := exists_mem_eq_sup (astralSplits 𝒞 C) hne fun A =>
        dpValue W 𝒞 A + dpValue W 𝒞 (C \ A) + ((W A (C \ A) Cᶜ : ℝ) : WithBot ℝ)
      have hval := hsup.trans hvalA
      have hopt : A ∈ dpOptimalSplits W 𝒞 C := mem_filter.2 ⟨hA, hval⟩
      rw [hval] at hC
      have hbot₁ : dpValue W 𝒞 A ≠ ⊥ := fun hb => hC (by rw [hb]; simp)
      have hbot₂ : dpValue W 𝒞 (C \ A) ≠ ⊥ := fun hb => hC (by rw [hb]; simp)
      obtain ⟨R₁, hR₁⟩ := ih _ (hn ▸ card_lt_of_mem_astralSplits hA) hbot₁ rfl
      obtain ⟨R₂, hR₂⟩ := ih _ (hn ▸ card_sdiff_lt_of_mem_astralSplits hA) hbot₂ rfl
      exact ⟨_, .node hopt hR₁ hR₂⟩

/-- **Correctness of the recursion.** For a weight symmetric in its first two parts, the value of `C`
is the largest weight of a binary tree on `C` with clusters in `𝒞`, every tree that backtracking
produces is such a tree attaining it, and one exists when `C` has such a tree.

This is the argument of Mirarab et al. 2014 for ASTRAL's weight (`Phylogenetics.astralValue_eq_max`),
applied to the weight `W`. The weight of a tree with two subtrees `A` and `B` is the sum of their
weights and of `W(A | B | S \ (A ∪ B))`, since `W` is symmetric in its first two parts; so by
induction on `C`, every binary tree on `C` with clusters in `𝒞` weighs at most the value of `C`, and
backtracking assembles such a tree that attains it. -/
theorem dpValue_spec (hW : ∀ A B C, W A B C = W B A C) {C : Finset X}
    (h : ∃ R, IsBinaryClusterTree 𝒞 C R) :
    (∃ R, IsDPTraceback W 𝒞 C R) ∧
      ∀ R, IsDPTraceback W 𝒞 C R → IsBinaryClusterTree 𝒞 C R ∧
        dpValue W 𝒞 C = ((dpTreeWeight W R : ℝ) : WithBot ℝ) ∧
        ∀ R', IsBinaryClusterTree 𝒞 C R' → dpTreeWeight W R' ≤ dpTreeWeight W R := by
  have hne : dpValue W 𝒞 C ≠ ⊥ := by
    obtain ⟨R, hR⟩ := h
    intro hb
    have hle := dp_coe_treeWeight_le hW hR
    rw [hb, le_bot_iff] at hle
    exact WithBot.coe_ne_bot hle
  refine ⟨dp_exists_traceback hne, fun R hR => ?_⟩
  obtain ⟨hRt, hval⟩ := dp_traceback_spec hW hR
  refine ⟨hRt, hval, fun R' hR' => ?_⟩
  have hle := dp_coe_treeWeight_le hW hR'
  rw [hval] at hle
  exact_mod_cast hle

/-- Every binary tree on `C` with clusters in `𝒞` whose weight is the value of `C` is a result of
backtracking, under some rule for breaking ties.

This is the argument for ASTRAL's weight (`Astral.isTraceback_of_eq` in the formalization of
Mirarab et al. 2014), applied to the weight `W`. At the root, the value of `C` is at least the values
of the two parts of the split of the tree plus the weight of the split, and each subtree weighs at
most the value of its root; so all these inequalities are equalities, and the split is optimal. -/
theorem isDPTraceback_of_eq (hW : ∀ A B C, W A B C = W B A C) {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R)
    (h : dpValue W 𝒞 C = ((dpTreeWeight W R : ℝ) : WithBot ℝ)) : IsDPTraceback W 𝒞 C R := by
  revert h
  induction hR with
  | leaf x => exact fun _ => .leaf x
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    intro h
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hcard : (A ∪ B).card ≠ 1 := by
      rw [card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hmem : A ∈ astralSplits 𝒞 (A ∪ B) :=
      mem_filter.2 ⟨hA, hAne, dp_ssubset_union_left_of hBne hAB, by rwa [hsd]⟩
    have hw := dp_treeWeight_node hW hRA hRB hAB
    -- `V(A) + V(B) + W ≤ V(A ∪ B)`, the weight of the tree, with `weight(R_A) ≤ V(A)` and
    -- `weight(R_B) ≤ V(B)`: all are equalities
    have hle : dpValue W 𝒞 A + dpValue W 𝒞 B + ((W A B (A ∪ B)ᶜ : ℝ) : WithBot ℝ) ≤
        dpValue W 𝒞 (A ∪ B) := by
      rw [dp_value_of_card_ne_one hcard]
      have := le_sup (f := fun A' => dpValue W 𝒞 A' + dpValue W 𝒞 ((A ∪ B) \ A') +
        ((W A' ((A ∪ B) \ A') (A ∪ B)ᶜ : ℝ) : WithBot ℝ)) hmem
      simpa only [hsd] using this
    obtain ⟨a, ha, hRAa⟩ := WithBot.coe_le_iff.1 (dp_coe_treeWeight_le hW hRA)
    obtain ⟨b, hb, hRBb⟩ := WithBot.coe_le_iff.1 (dp_coe_treeWeight_le hW hRB)
    rw [h, hw, ha, hb] at hle
    have hle' : a + b + W A B (A ∪ B)ᶜ ≤
        dpTreeWeight W RA + dpTreeWeight W RB + W A B (A ∪ B)ᶜ := by
      exact_mod_cast hle
    have haeq : dpValue W 𝒞 A = ((dpTreeWeight W RA : ℝ) : WithBot ℝ) := by
      rw [ha]
      congr 1
      linarith
    have hbeq : dpValue W 𝒞 B = ((dpTreeWeight W RB : ℝ) : WithBot ℝ) := by
      rw [hb]
      congr 1
      linarith
    have hopt : A ∈ dpOptimalSplits W 𝒞 (A ∪ B) := mem_filter.2 ⟨hmem, by
      rw [hsd, h, hw, haeq, hbeq, WithBot.coe_add, WithBot.coe_add]⟩
    exact .node hopt (ihA haeq) (by rw [hsd]; exact ihB hbeq)

end AstralPro
