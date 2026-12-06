module

public import AstralPro.Rooting.Claim1

/-!
# Algorithm 1: tagging and rooting gene trees

Zhang et al. 2020, "Tagging and Rooting Gene Trees" and Algorithm 1. `TAG(u)` tags a node as a
speciation when the species below its two children are disjoint, and as a duplication otherwise, and
adds to the score of `u` the number of duplications and losses that the node needs, letting
incomplete lineage sorting explain the rest: one duplication when its children have the same species
(scenario 1), and one more loss when the species of one child contain those of the other (scenario
2), two more otherwise (scenario 3). `TAGANDROOT` roots the unrooted gene tree on an edge whose
rooting has the smallest score.

The rooted trees are given by their clusters on the genes `L`, with the species map `α : L → X`; an
unrooted tree by the sides of its splits, and its rooting on the edge with side `C` by
`rerootClusters`.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- Algorithm 1's tag of the node `U` of `H`: a speciation exactly when the species below its
children are pairwise disjoint. -/
def tagSpec (H : Finset (Finset L)) (α : L → X) (U : Finset L) : Bool :=
  decide (∀ A ∈ childClusters H U, ∀ B ∈ childClusters H U, A ≠ B → Disjoint (A.image α) (B.image α))

/-- What `TAG(u)` adds at the node `U` of `H`: `0` for a speciation; for a duplication, `1` if
`α(u_l) = α(u_r)`, `2` if one of `α(u_l)`, `α(u_r)` is `α(u)` and they differ, `3` otherwise. -/
def tagCost (H : Finset (Finset L)) (α : L → X) (U : Finset L) : ℕ :=
  if 2 ≤ #U then
    if tagSpec H α U then 0
    else if ∃ A ∈ childClusters H U, A.image α = U.image α then
      (if ∀ A ∈ childClusters H U, ∀ B ∈ childClusters H U, A.image α = B.image α then 1 else 2)
    else 3
  else 0

/-- `TAG(u)`: the score of the node `U`, computed recursively, `TAG(u_l) + TAG(u_r)` plus what `U`
adds. -/
def tagScore (H : Finset (Finset L)) (α : L → X) (U : Finset L) : ℕ :=
  if 2 ≤ #U then
    (∑ A ∈ (childClusters H U).attach, tagScore H α A.1) + tagCost H α U
  else 0
termination_by #U
decreasing_by exact card_lt_card (mem_filter.1 A.2).2.1

/-- `TAGANDROOT`: rooting the unrooted tree `T` (the sides of its splits) on the edge with side `C`
minimizes the score: `C` is a possible output of the loop of Algorithm 1, whatever the order of the
edges. -/
def IsTagAndRootOutput (T : Finset (Finset L)) (α : L → X) (C : Finset L) : Prop :=
  C ∈ T ∧ ∀ C' ∈ T, tagScore (rerootClusters T C) α univ ≤ tagScore (rerootClusters T C') α univ

/-! ### The node costs and the recursion -/

omit [Fintype X] in
/-- Algorithm 1 tags a node as a speciation exactly when its children have pairwise disjoint
species. -/
theorem root_tagSpec_eq_true_iff {H : Finset (Finset L)} {α : L → X} {U : Finset L} :
    tagSpec H α U = true ↔ ∀ A ∈ childClusters H U, ∀ B ∈ childClusters H U, A ≠ B →
      Disjoint (A.image α) (B.image α) := by
  unfold tagSpec
  exact decide_eq_true_iff

omit [Fintype X] in
/-- `TAG` adds nothing at a speciation. -/
theorem root_tagCost_of_tagSpec {H : Finset (Finset L)} {α : L → X} {U : Finset L}
    (h : tagSpec H α U = true) : tagCost H α U = 0 := by
  unfold tagCost
  split_ifs <;> simp_all

omit [Fintype X] in
/-- What `TAG` adds at a node depends only on its children. -/
theorem root_tagCost_congr {H H' : Finset (Finset L)} {α : L → X} {U : Finset L}
    (h : childClusters H U = childClusters H' U) : tagCost H α U = tagCost H' α U := by
  unfold tagCost tagSpec
  rw [h]

/-- The clusters inside a cluster `A` with two leaves or more: `A`, and the clusters inside its
children. -/
theorem root_filter_subset_eq {H : Finset (Finset L)} (hH : IsHierarchy H) {A : Finset L}
    (hA : A ∈ H) (h2 : 2 ≤ #A) :
    H.filter (· ⊆ A) = insert A ((childClusters H A).biUnion fun B => H.filter (· ⊆ B)) ∧
      A ∉ (childClusters H A).biUnion (fun B => H.filter (· ⊆ B)) ∧
      ((childClusters H A : Set (Finset L)).PairwiseDisjoint fun B => H.filter (· ⊆ B)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext D
    simp only [mem_filter, mem_insert, mem_biUnion]
    constructor
    · rintro ⟨hD, hDA⟩
      by_cases h : D = A
      · exact Or.inl h
      · obtain ⟨B, hB, hDB⟩ := hH.exists_mem_childClusters_superset hD
          (ssubset_of_subset_of_ne hDA h)
        exact Or.inr ⟨B, hB, hD, hDB⟩
    · rintro (rfl | ⟨B, hB, hD, hDB⟩)
      · exact ⟨hA, Subset.rfl⟩
      · exact ⟨hD, hDB.trans (mem_childClusters.1 hB).2.1.subset⟩
  · simp only [mem_biUnion, mem_filter, not_exists, not_and]
    intro B hB _ hAB
    exact not_subset_of_ssubset (mem_childClusters.1 hB).2.1 hAB
  · intro B hB B' hB' hne
    rw [Function.onFun, disjoint_left]
    intro D hD hD'
    obtain ⟨d, hd⟩ := hH.2.2.1 D (mem_filter.1 hD).1
    exact disjoint_left.1 (hH.disjoint_of_mem_childClusters hB hB' hne) ((mem_filter.1 hD).2 hd)
      ((mem_filter.1 hD').2 hd)

/-- A sum over the clusters inside a cluster `A ∈ H` with two leaves or more: the term of `A` and the
sums over the clusters inside its children. -/
theorem root_sum_filter_subset {H : Finset (Finset L)} (hH : IsHierarchy H) {A : Finset L}
    (hA : A ∈ H) (h2 : 2 ≤ #A) (f : Finset L → ℕ) :
    ∑ U ∈ H.filter (· ⊆ A), f U = f A + ∑ B ∈ childClusters H A, ∑ U ∈ H.filter (· ⊆ B), f U := by
  obtain ⟨heq, hnot, hdisj⟩ := root_filter_subset_eq hH hA h2
  rw [heq, sum_insert hnot, sum_biUnion hdisj]

omit [Fintype X] in
/-- `TAG(u)` is the sum of what the nodes below `u` add. -/
theorem root_tagScore_eq {H : Finset (Finset L)} (hH : IsHierarchy H) (α : L → X) {A : Finset L}
    (hA : A ∈ H) : tagScore H α A = ∑ U ∈ H.filter (· ⊆ A), tagCost H α U := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rw [tagScore]
    split_ifs with h2
    · rw [sum_attach (childClusters H A) (fun B => tagScore H α B), root_sum_filter_subset hH hA h2,
        add_comm]
      refine congrArg (tagCost H α A + ·) (sum_congr rfl fun B hB => ?_)
      exact ih B (mem_childClusters.1 hB).2.1 (mem_childClusters.1 hB).1
    · refine (sum_eq_zero fun U hU => ?_).symm
      have : #U < 2 := lt_of_le_of_lt (card_le_card (mem_filter.1 hU).2) (by omega)
      unfold tagCost
      rw [ite_eq_right (by omega)]

/-- In a binary hierarchy, a node with two distinct children `A`, `B` has exactly these children,
and two leaves or more. -/
theorem root_childClusters_eq_of_ne {H : Finset (Finset L)} (hH : IsBinaryHierarchy H)
    {U A B : Finset L} (hU : U ∈ H) (hA : A ∈ childClusters H U) (hB : B ∈ childClusters H U)
    (hAB : A ≠ B) : childClusters H U = {A, B} ∧ 2 ≤ #U ∧ A ∪ B = U := by
  have hAne := hH.1.2.2.1 A (mem_childClusters.1 hA).1
  have hBne := hH.1.2.2.1 B (mem_childClusters.1 hB).1
  have hdisj := hH.1.disjoint_of_mem_childClusters hA hB hAB
  have h2 : 2 ≤ #U := by
    have := card_le_card (union_subset (mem_childClusters.1 hA).2.1.subset
      (mem_childClusters.1 hB).2.1.subset)
    rw [card_union_of_disjoint hdisj] at this
    have := hAne.card_pos
    have := hBne.card_pos
    omega
  have hch : childClusters H U = {A, B} := by
    rw [root_childClusters_eq_pair hH hU h2 hA]
    rw [root_childClusters_eq_pair hH hU h2 hA, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · rfl
  refine ⟨hch, h2, ?_⟩
  have := hH.1.sup_childClusters h2
  rw [hch, sup_insert, sup_singleton] at this
  exact this

omit [Fintype X] in
/-- The tag of a node with the two children `A`, `B`: a speciation exactly when their species are
disjoint. -/
theorem root_tagSpec_iff {H : Finset (Finset L)} (hH : IsBinaryHierarchy H) (α : L → X)
    {U A B : Finset L} (hU : U ∈ H) (hA : A ∈ childClusters H U) (hB : B ∈ childClusters H U)
    (hAB : A ≠ B) : tagSpec H α U = true ↔ Disjoint (A.image α) (B.image α) := by
  rw [root_tagSpec_eq_true_iff, (root_childClusters_eq_of_ne hH hU hA hB hAB).1]
  constructor
  · exact fun h => h A (mem_insert_self _ _) B (mem_insert_of_mem (mem_singleton_self _)) hAB
  · intro h A' hA' B' hB' hne
    rw [mem_insert, mem_singleton] at hA' hB'
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
    · exact absurd rfl hne
    · exact h
    · exact h.symm
    · exact absurd rfl hne

/-- The sizes of the internal clusters inside a cluster `A` of a binary hierarchy sum to at most
`|A|(|A| + 1)/2 - 1`, the value for a caterpillar. -/
theorem root_two_mul_sum_card_le {H : Finset (Finset L)} (hH : IsBinaryHierarchy H)
    {A : Finset L} (hA : A ∈ H) :
    2 * ∑ U ∈ H.filter (· ⊆ A), (if 2 ≤ #U then #U else 0) + 2 ≤ #A * (#A + 1) := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases h2 : 2 ≤ #A
    · obtain ⟨B, hB⟩ : (childClusters H A).Nonempty :=
        card_pos.1 (lt_of_lt_of_le two_pos (hH.1.two_le_card_childClusters h2))
      have hsd := root_sdiff_mem_childClusters hH hA h2 hB
      rw [root_sum_filter_subset hH.1 hA h2, root_childClusters_eq_pair hH hA h2 hB,
        sum_pair (root_ne_sdiff hH.1 hB), ite_eq_left h2]
      have ihB := ih B (mem_childClusters.1 hB).2.1 (mem_childClusters.1 hB).1
      have ihC := ih (A \ B) (mem_childClusters.1 hsd).2.1 (mem_childClusters.1 hsd).1
      have hc : #(A \ B) + #B = #A := card_sdiff_add_card_eq_card (mem_childClusters.1 hB).2.1.subset
      have hb1 : 1 ≤ #B := (hH.1.2.2.1 B (mem_childClusters.1 hB).1).card_pos
      have hc1 : 1 ≤ #(A \ B) := (hH.1.2.2.1 _ (mem_childClusters.1 hsd).1).card_pos
      rw [← hc]
      rw [← hc] at h2
      nlinarith
    · have h0 : ∑ U ∈ H.filter (· ⊆ A), (if 2 ≤ #U then #U else 0) = 0 :=
        sum_eq_zero fun U hU => ite_eq_right
          (by have := card_le_card (mem_filter.1 hU).2; omega)
      rw [h0]
      have := (hH.1.2.2.1 A hA).card_pos
      nlinarith

omit [Fintype X] in
/-- **`TAG` counts the events** (`alg1:score`). The score of the root is the sum, over the nodes, of
what each adds. -/
theorem tagScore_univ (H : Finset (Finset L)) (hH : IsBinaryHierarchy H) (α : L → X) :
    tagScore H α univ = ∑ U ∈ H, tagCost H α U := by
  rw [root_tagScore_eq hH.1 α hH.1.1, filter_true_of_mem fun U _ => subset_univ U]

omit [Fintype X] in
/-- **The three scenarios** (`alg1:cost`). At a node with children `A`, `B`, what `TAG` adds is `0`
for a speciation, and for a duplication one duplication plus the losses: none when `α(A) = α(B)`, one
when one of `α(A)`, `α(B)` strictly contains the other, two otherwise. -/
theorem tagCost_eq {H : Finset (Finset L)} (hH : IsBinaryHierarchy H) (α : L → X) {U A B : Finset L}
    (hU : U ∈ H) (hA : A ∈ childClusters H U) (hB : B ∈ childClusters H U) (hAB : A ≠ B) :
    tagCost H α U =
      if Disjoint (A.image α) (B.image α) then 0
      else 1 + (if A.image α = B.image α then 0
        else if A.image α ⊂ B.image α ∨ B.image α ⊂ A.image α then 1 else 2) := by
  obtain ⟨hch, h2, hAB'⟩ := root_childClusters_eq_of_ne hH hU hA hB hAB
  have hsp := root_tagSpec_iff hH α hU hA hB hAB
  unfold tagCost
  rw [ite_eq_left h2]
  by_cases hd : Disjoint (A.image α) (B.image α)
  · rw [ite_eq_left (hsp.2 hd), ite_eq_left hd]
  · rw [ite_eq_right fun h => hd (hsp.1 h), ite_eq_right hd]
    have hUi : U.image α = A.image α ∪ B.image α := by rw [← hAB', image_union]
    have c1 : (∃ A' ∈ childClusters H U, A'.image α = U.image α) ↔
        (B.image α ⊆ A.image α ∨ A.image α ⊆ B.image α) := by
      rw [hch, hUi]
      simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h)
        · exact Or.inl (h ▸ subset_union_right)
        · exact Or.inr (h ▸ subset_union_left)
      · rintro (h | h)
        · exact Or.inl (union_eq_left.2 h).symm
        · exact Or.inr (union_eq_right.2 h).symm
    have c2 : (∀ A' ∈ childClusters H U, ∀ B' ∈ childClusters H U, A'.image α = B'.image α) ↔
        A.image α = B.image α := by
      rw [hch]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨⟨-, h⟩, -⟩
        exact h
      · intro h
        exact ⟨⟨trivial, h⟩, h.symm, trivial⟩
    simp only [c1, c2]
    by_cases hab : A.image α = B.image α
    · rw [ite_eq_left (show B.image α ⊆ A.image α ∨ A.image α ⊆ B.image α by rw [hab]; simp),
        ite_eq_left hab, ite_eq_left hab]
    · rw [ite_eq_right hab, ite_eq_right hab]
      by_cases hsub : B.image α ⊆ A.image α ∨ A.image α ⊆ B.image α
      · rw [ite_eq_left hsub, ite_eq_left]
        rcases hsub with h | h
        · exact Or.inr (Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hab⟩)
        · exact Or.inl (Finset.ssubset_iff_subset_ne.2 ⟨h, hab⟩)
      · rw [ite_eq_right hsub, ite_eq_right]
        rintro (h | h)
        · exact hsub (Or.inr h.subset)
        · exact hsub (Or.inl h.subset)

omit [Fintype X] in
/-- **The tags of Algorithm 1** (`alg1:tags`). They satisfy Definition 1, and a node is tagged as a
duplication only when no tagging satisfying Definition 1 can tag it as a speciation. -/
theorem tagSpec_iff {H : Finset (Finset L)} (hH : IsBinaryHierarchy H) (α : L → X) {U A B : Finset L}
    (hU : U ∈ H) (hA : A ∈ childClusters H U) (hB : B ∈ childClusters H U) (hAB : A ≠ B) :
    tagSpec H α U = true ↔ Disjoint (A.image α) (B.image α) :=
  root_tagSpec_iff hH α hU hA hB hAB

/-- **The running time of `TAG`** (`alg1:time:tag`, "quadratic time per rooting"). Charging each node the
sizes of the species sets that it compares, at most the number of genes below it, `TAG` costs at most
`m²` operations on a tree with `m` genes. -/
theorem tag_operations_le (H : Finset (Finset L)) (hH : IsBinaryHierarchy H) :
    ∑ U ∈ H.filter (fun U => 2 ≤ #U), #U ≤ Fintype.card L ^ 2 := by
  -- the `m` singletons are among the `2m - 1` clusters, so at most `m - 1` clusters are internal
  have hcard := counts_card_eq hH
  have hsing : Fintype.card L ≤ #(H.filter fun U => ¬ 2 ≤ #U) := by
    have hsub : (univ : Finset L).image (fun x => ({x} : Finset L)) ⊆
        H.filter fun U => ¬ 2 ≤ #U := by
      intro U hU
      obtain ⟨x, -, rfl⟩ := mem_image.1 hU
      exact mem_filter.2 ⟨hH.1.2.1 x, by simp⟩
    have := card_le_card hsub
    rwa [card_image_of_injective _ singleton_injective, card_univ] at this
  have hsplit := card_filter_add_card_filter_not (s := H) (fun U => 2 ≤ #U)
  have hint : #(H.filter fun U => 2 ≤ #U) ≤ Fintype.card L - 1 := by omega
  -- each internal cluster has at most `m` genes
  calc ∑ U ∈ H.filter (fun U => 2 ≤ #U), #U ≤ #(H.filter fun U => 2 ≤ #U) • Fintype.card L :=
        sum_le_card_nsmul _ _ _ fun U _ => card_le_univ U
    _ ≤ (Fintype.card L - 1) * Fintype.card L := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ hint
    _ ≤ Fintype.card L ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)

/-- **The running time of `TAGANDROOT`** (`alg1:time`, "cubic time to find an optimal rooting"). Over
the sides of the `2m - 3` edges of a binary unrooted tree with `m ≥ 2` genes, each rooting counted
twice, at most `2m³` operations. -/
theorem tagAndRoot_operations_le (T : Finset (Finset L)) (hT : IsBinaryTree T) :
    ∑ C ∈ T, ∑ U ∈ (rerootClusters T C).filter (fun U => 2 ≤ #U), #U ≤
      2 * Fintype.card L ^ 3 := by
  by_cases hn : Fintype.card L < 2
  · -- no cluster has two genes
    have h0 : ∀ C ∈ T, ∑ U ∈ (rerootClusters T C).filter (fun U => 2 ≤ #U), #U = 0 := fun C _ => by
      rw [filter_false_of_mem fun U _ => by have := card_le_univ U; omega, sum_empty]
    rw [sum_eq_zero h0]
    exact Nat.zero_le _
  obtain ⟨H₀, hH₀, rfl, hbin⟩ := hT
  have hH₀b : IsBinaryHierarchy H₀ := isBinaryHierarchy_iff_card_childClusters.2 ⟨hH₀, hbin⟩
  have huu : unroot (unroot H₀) = unroot H₀ := by
    ext D
    rw [mem_unroot]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact compl_mem_unroot.1 h
    · exact fun h => Or.inl ⟨h, (counts_nonempty_of_mem_unroot hH₀ h).2⟩
  -- each side gives a rooting, a binary rooted tree, with at most `m(m + 1)/2` operations
  have hper : ∀ C ∈ unroot H₀,
      2 * ∑ U ∈ (rerootClusters (unroot H₀) C).filter (fun U => 2 ≤ #U), #U ≤
        Fintype.card L * (Fintype.card L + 1) := by
    intro C hC
    have hR : IsBinaryHierarchy (rerootClusters (unroot H₀) C) := by
      unfold rerootClusters
      rw [huu]
      exact (counts_reroot_spec hH₀b (by omega) hC).1
    have := root_two_mul_sum_card_le hR hR.1.1
    rw [filter_true_of_mem fun U _ => subset_univ U, card_univ, ← sum_filter] at this
    omega
  -- the unrooted tree has `2(2m - 3)` sides
  have hsum : 2 * ∑ C ∈ unroot H₀,
      ∑ U ∈ (rerootClusters (unroot H₀) C).filter (fun U => 2 ≤ #U), #U ≤
        2 * (2 * Fintype.card L - 3) * (Fintype.card L * (Fintype.card L + 1)) := by
    rw [mul_sum, ← counts_card_unroot hH₀b (by omega), ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hper
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card L = k + 2 := ⟨Fintype.card L - 2, by omega⟩
  rw [hk] at hsum ⊢
  have hk' : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  rw [hk'] at hsum
  nlinarith

omit [Fintype X] in
/-- **Rooting along speciations** (`claim1:duploss`, the supplement's sketch of Claim 1). Rerooting a
binary rooted tree on the branch above a cluster `C` when every node strictly above `C` is tagged as
a speciation by Algorithm 1 keeps the number of duplications and losses; so a rooting that minimizes
it still does after the move. -/
theorem tagScore_reroot {H : Finset (Finset L)} (hH : IsBinaryHierarchy H) (α : L → X)
    {C : Finset L} (hC : C ∈ H) (hCu : C ≠ univ)
    (hpath : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → tagSpec H α V = true) :
    tagScore (rerootClusters H C) α univ = tagScore H α univ := by
  have hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α) :=
    fun V hV h2 hCV => root_tagSpec_eq_true_iff.1 (hpath V hV h2 hCV)
  have hR := (root_isBinaryHierarchy_reroot hH hC hCu).1
  rw [tagScore_univ _ hR, tagScore_univ _ hH]
  -- the nodes off the path above `C` keep their children
  have hKR : H.filter (fun U => U ⊆ C ∨ U ⊆ Cᶜ) ⊆ rerootClusters H C := fun U hU =>
    root_mem_reroot_of_kept hH.1 hC hCu (mem_filter.1 hU).1 (mem_filter.1 hU).2
  -- the new nodes, the root and the path, have children with disjoint species
  have e1 : ∑ U ∈ H.filter (fun U => U ⊆ C ∨ U ⊆ Cᶜ), tagCost (rerootClusters H C) α U =
      ∑ U ∈ rerootClusters H C, tagCost (rerootClusters H C) α U :=
    sum_subset hKR fun U hU hUK => root_tagCost_of_tagSpec (root_tagSpec_eq_true_iff.2
      fun A hA B hB hAB => root_new_disjoint hH hC hCu hsp hU (fun h => hUK (mem_filter.2 h)) hA
        hB hAB)
  -- the old root and the path were speciations
  have e2 : ∑ U ∈ H.filter (fun U => U ⊆ C ∨ U ⊆ Cᶜ), tagCost H α U = ∑ U ∈ H, tagCost H α U := by
    refine sum_subset (filter_subset _ _) fun U hU hUK => ?_
    have hCU : C ⊂ U := by
      by_contra h
      exact hUK (mem_filter.2 ⟨hU, (root_kept_iff hH.1 hC hU).2 h⟩)
    have h2 : 2 ≤ #U := by
      have := card_lt_card hCU
      have := (hH.1.2.2.1 C hC).card_pos
      omega
    exact root_tagCost_of_tagSpec (hpath U hU h2 hCU)
  rw [← e1, ← e2]
  exact sum_congr rfl fun U hU => root_tagCost_congr
    (root_childClusters_reroot_of_kept hH.1 hC hCu (mem_filter.1 hU).1 (mem_filter.1 hU).2)

end AstralPro
