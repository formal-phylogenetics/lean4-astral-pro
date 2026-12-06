module

public import AstralPro.Score.Quartets

/-!
# Lemma 2: counting the SQ classes mapped from left

Zhang et al. 2020, "Weight Calculation", Lemma 2 and formula (3), with its proof in the supplement
(equations (S1), (S2)): for a speciation node `w` with left child `w₁` and right child `w₂` and a
tripartition `P`, the number of SQ classes anchored at `w` and mapped from left to `P` is
`QI_pro(P, M_w)`.
-/

@[expose] public section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `(P₁|P₂|P₃)` is a tripartition of the species: three nonempty, pairwise disjoint parts that cover
`X`. -/
structure IsTripartition (P₁ P₂ P₃ : Finset X) : Prop where
  nonempty₁ : P₁.Nonempty
  nonempty₂ : P₂.Nonempty
  nonempty₃ : P₃.Nonempty
  disjoint₁₂ : Disjoint P₁ P₂
  disjoint₁₃ : Disjoint P₁ P₃
  disjoint₂₃ : Disjoint P₂ P₃
  cover : P₁ ∪ P₂ ∪ P₃ = univ

/-! ### Configurations of four species -/

section Configurations

omit [Fintype X]

/-- The sets of four species made of two species of `A`, one of `B` and one of `C`. -/
private def lemma2_cfg (A B C : Finset X) : Finset (Finset X) :=
  (A.powersetCard 2 ×ˢ B ×ˢ C).image fun t => insert t.2.1 (insert t.2.2 t.1)

private theorem lemma2_mem_cfg {A B C s : Finset X} :
    s ∈ lemma2_cfg A B C ↔ ∃ p ⊆ A, #p = 2 ∧ ∃ y ∈ B, ∃ z ∈ C, insert y (insert z p) = s := by
  simp only [lemma2_cfg, mem_image, mem_product, mem_powersetCard, Prod.exists]
  constructor
  · rintro ⟨p, y, z, ⟨⟨hp, hp2⟩, hy, hz⟩, rfl⟩
    exact ⟨p, hp, hp2, y, hy, z, hz, rfl⟩
  · rintro ⟨p, hp, hp2, y, hy, z, hz, rfl⟩
    exact ⟨p, y, z, ⟨⟨hp, hp2⟩, hy, hz⟩, rfl⟩

/-- In a set of species `{y, z} ∪ p` with `p ⊆ A`, `y ∈ B`, `z ∈ C` and `A, B, C` pairwise
disjoint, the species of `A`, of `B` and of `C` are `p`, `y` and `z`. -/
private theorem lemma2_inter_cfg {A B C p : Finset X} {y z : X} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hp : p ⊆ A) (hy : y ∈ B) (hz : z ∈ C) :
    insert y (insert z p) ∩ A = p ∧ insert y (insert z p) ∩ B = {y} ∧
      insert y (insert z p) ∩ C = {z} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_inter, mem_insert, mem_singleton]
  · constructor
    · rintro ⟨rfl | rfl | hx, hxA⟩
      · exact absurd hy (disjoint_left.1 hAB hxA)
      · exact absurd hz (disjoint_left.1 hAC hxA)
      · exact hx
    · exact fun hx => ⟨Or.inr (Or.inr hx), hp hx⟩
  · constructor
    · rintro ⟨rfl | rfl | hx, hxB⟩
      · rfl
      · exact absurd hz (disjoint_left.1 hBC hxB)
      · exact absurd hxB (disjoint_left.1 hAB (hp hx))
    · rintro rfl
      exact ⟨Or.inl rfl, hy⟩
  · constructor
    · rintro ⟨rfl | rfl | hx, hxC⟩
      · exact absurd hy (disjoint_right.1 hBC hxC)
      · rfl
      · exact absurd hxC (disjoint_left.1 hAC (hp hx))
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), hz⟩

/-- The number of sets of species made of two species of `A`, one of `B` and one of `C`, for `A`,
`B`, `C` pairwise disjoint: `C(|A|, 2) |B| |C|`. -/
private theorem lemma2_card_cfg {A B C : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : #(lemma2_cfg A B C) = (#A).choose 2 * #B * #C := by
  unfold lemma2_cfg
  rw [card_image_of_injOn, card_product, card_product, card_powersetCard, mul_assoc]
  rintro ⟨p, y, z⟩ ht ⟨p', y', z'⟩ ht' he
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at ht ht'
  simp only at he
  obtain ⟨h1, h2, h3⟩ := lemma2_inter_cfg hAB hAC hBC ht.1.1 ht.2.1 ht.2.2
  obtain ⟨h1', h2', h3'⟩ := lemma2_inter_cfg hAB hAC hBC ht'.1.1 ht'.2.1 ht'.2.2
  rw [he] at h1 h2 h3
  rw [h1] at h1'
  rw [h2] at h2'
  rw [h3] at h3'
  simp only [Prod.mk.injEq]
  exact ⟨h1', singleton_inj.1 h2', singleton_inj.1 h3'⟩

/-- Three distinct indices cover `Fin 3`. -/
private theorem lemma2_fin3_cover : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    l = i ∨ l = j ∨ l = k := by
  decide

/-- In a set of species `{y, z} ∪ p` with two species `p` in the part `P_i`, `y` in `P_j` and `z`
in `P_k`, for distinct `i, j, k`, there are four species and every part meets them. -/
private theorem lemma2_cfg_facts {P : Fin 3 → Finset X}
    (hP : ∀ l l', l ≠ l' → Disjoint (P l) (P l')) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {p : Finset X} {y z : X} (hp : p ⊆ P i) (hp2 : #p = 2) (hy : y ∈ P j)
    (hz : z ∈ P k) :
    #(insert y (insert z p)) = 4 ∧ ∀ l, (P l ∩ insert y (insert z p)).Nonempty := by
  have hzp : z ∉ p := fun h => disjoint_left.1 (hP i k hik) (hp h) hz
  have hyzp : y ∉ insert z p := by
    rw [mem_insert, not_or]
    exact ⟨fun h => disjoint_left.1 (hP j k hjk) hy (h ▸ hz),
      fun h => disjoint_left.1 (hP i j hij) (hp h) hy⟩
  refine ⟨by rw [card_insert_of_notMem hyzp, card_insert_of_notMem hzp, hp2], fun l => ?_⟩
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #p)
  rcases lemma2_fin3_cover i j k l hij hik hjk with rfl | rfl | rfl
  · exact ⟨x, mem_inter.2 ⟨hp hx, mem_insert_of_mem (mem_insert_of_mem hx)⟩⟩
  · exact ⟨y, mem_inter.2 ⟨hy, mem_insert_self _ _⟩⟩
  · exact ⟨z, mem_inter.2 ⟨hz, mem_insert_of_mem (mem_insert_self _ _)⟩⟩

/-- `{p, q, y, z} = {y, z} ∪ {p, q}`. -/
private theorem lemma2_insert_eq {α : Type*} [DecidableEq α] (p q y z : α) :
    ({p, q, y, z} : Finset α) = insert y (insert z {p, q}) := by
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

/-- The cases of the count: a permutation `σ` of the parts of `P` and a kind `t`, encoded by the
cells of the two species of the cherry, of the third species and of the fourth species. The cell
`(l, m)` is the set of species of the part numbered `l` of `P = (P₁|P₂|P₃)` and of the set numbered
`m` of `M_w = (M₁|M₂|M₃)`, both numbered from `0`. Kind `0` is balanced, with the cells
`(σ 0, 0)`, `(σ 1, 1)`, `(σ 2, 1)`: the cherry in `M₁`, the two other species in `M₂`. Kinds `1` and
`2` are unbalanced, with the cells `(σ 0, 0)`, `(σ 1, 1)`, `(σ 2, 2)` (the cherry in `M₁`, the third
species in `M₂`, the fourth in `M₃`) and `(σ 1, 1)`, `(σ 0, 0)`, `(σ 2, 2)` (the cherry in `M₂`,
the third species in `M₁`, the fourth in `M₃`). -/
private def lemma2_code (c : Equiv.Perm (Fin 3) × Fin 3) :
    (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) :=
  ![((c.1 0, 0), (c.1 1, 1), (c.1 2, 1)), ((c.1 0, 0), (c.1 1, 1), (c.1 2, 2)),
    ((c.1 1, 1), (c.1 0, 0), (c.1 2, 2))] c.2

/-- The number of species in each cell `(l, m)` in a case. -/
private def lemma2_sigOf (e : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) (l m : Fin 3) :
    ℕ :=
  if l = e.1.1 then (if m = e.1.2 then 2 else 0)
  else if l = e.2.1.1 then (if m = e.2.1.2 then 1 else 0)
  else if l = e.2.2.1 then (if m = e.2.2.2 then 1 else 0) else 0

/-- **Step 4 of the proof of Lemma 2, the cases.** The cases that occur (a balanced case with the
parts of its two last species in increasing order) are told apart by their numbers of species in
each cell. -/
private theorem lemma2_sigOf_inj : ∀ c c' : Equiv.Perm (Fin 3) × Fin 3, (c.2 ≠ 0 ∨ c.1 1 < c.1 2) →
    (c'.2 ≠ 0 ∨ c'.1 1 < c'.1 2) →
    lemma2_sigOf (lemma2_code c) = lemma2_sigOf (lemma2_code c') → c = c' := by
  decide

/-- In each case, the cherry, the third species and the fourth species are in distinct parts. -/
private theorem lemma2_code_parts : ∀ c : Equiv.Perm (Fin 3) × Fin 3,
    (lemma2_code c).1.1 ≠ (lemma2_code c).2.1.1 ∧ (lemma2_code c).1.1 ≠ (lemma2_code c).2.2.1 ∧
      (lemma2_code c).2.1.1 ≠ (lemma2_code c).2.2.1 := by
  decide

/-- Three indices that cover `Fin 3` are distinct. -/
private theorem lemma2_fin3_distinct : ∀ i j k : Fin 3, (∀ l, l = i ∨ l = j ∨ l = k) →
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  decide

/-- Three distinct indices are the values of a permutation of `Fin 3`. -/
private theorem lemma2_perm : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  decide

/-- The cell `M_m ∩ P_l` of `q = (l, m)`. -/
private def lemma2_cell (M P : Fin 3 → Finset X) (q : Fin 3 × Fin 3) : Finset X := M q.2 ∩ P q.1

/-- The sets of species of a case. -/
private def lemma2_cfgOf (M P : Fin 3 → Finset X) (c : Equiv.Perm (Fin 3) × Fin 3) :
    Finset (Finset X) :=
  if c.2 ≠ 0 ∨ c.1 1 < c.1 2 then
    lemma2_cfg (lemma2_cell M P (lemma2_code c).1) (lemma2_cell M P (lemma2_code c).2.1)
      (lemma2_cell M P (lemma2_code c).2.2)
  else ∅

private theorem lemma2_cfgOf_zero (M P : Fin 3 → Finset X) (σ : Equiv.Perm (Fin 3)) :
    lemma2_cfgOf M P (σ, 0) = if σ 1 < σ 2 then
      lemma2_cfg (M 0 ∩ P (σ 0)) (M 1 ∩ P (σ 1)) (M 1 ∩ P (σ 2)) else ∅ := by
  simp [lemma2_cfgOf, lemma2_code, lemma2_cell]

private theorem lemma2_cfgOf_one (M P : Fin 3 → Finset X) (σ : Equiv.Perm (Fin 3)) :
    lemma2_cfgOf M P (σ, 1) = lemma2_cfg (M 0 ∩ P (σ 0)) (M 1 ∩ P (σ 1)) (M 2 ∩ P (σ 2)) := by
  simp [lemma2_cfgOf, lemma2_code, lemma2_cell]

private theorem lemma2_cfgOf_two (M P : Fin 3 → Finset X) (σ : Equiv.Perm (Fin 3)) :
    lemma2_cfgOf M P (σ, 2) = lemma2_cfg (M 1 ∩ P (σ 1)) (M 0 ∩ P (σ 0)) (M 2 ∩ P (σ 2)) := by
  simp [lemma2_cfgOf, lemma2_code, lemma2_cell]

/-- The numbers of species in the cells of a set of species of a case are those of the case, when
the parts `P_l` and the sets `M_m` are pairwise disjoint. -/
private theorem lemma2_sig {M P : Fin 3 → Finset X} (hM : ∀ m m', m ≠ m' → Disjoint (M m) (M m'))
    (hP : ∀ l l', l ≠ l' → Disjoint (P l) (P l'))
    {e : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3)} (hij : e.1.1 ≠ e.2.1.1)
    (hik : e.1.1 ≠ e.2.2.1) (hjk : e.2.1.1 ≠ e.2.2.1) {s : Finset X}
    (hs : s ∈ lemma2_cfg (lemma2_cell M P e.1) (lemma2_cell M P e.2.1) (lemma2_cell M P e.2.2)) :
    (fun l m => #(s ∩ P l ∩ M m)) = lemma2_sigOf e := by
  obtain ⟨⟨i, x⟩, ⟨j, x'⟩, ⟨k, x''⟩⟩ := e
  simp only [lemma2_cell] at hij hik hjk hs
  rw [lemma2_mem_cfg] at hs
  obtain ⟨p, hp, hp2, y, hy, z, hz, rfl⟩ := hs
  rw [mem_inter] at hy hz
  have hpM : p ⊆ M x := hp.trans inter_subset_left
  have hpP : p ⊆ P i := hp.trans inter_subset_right
  obtain ⟨h1, h2, h3⟩ := lemma2_inter_cfg (hP i j hij) (hP i k hik) (hP j k hjk) hpP hy.2 hz.2
  have hcard : ∀ (q : Finset X) (n : Fin 3) (r : ℕ), q ⊆ M n → #q = r →
      ∀ m, #(q ∩ M m) = if m = n then r else 0 := by
    intro q n r hq hr m
    split_ifs with hm
    · subst hm
      rw [inter_eq_left.2 hq, hr]
    · rw [disjoint_iff_inter_eq_empty.1 ((hM n m (Ne.symm hm)).mono_left hq), card_empty]
  funext l m
  unfold lemma2_sigOf
  by_cases hli : l = i
  · subst hli
    rw [ite_eq_left rfl, h1]
    exact hcard p x 2 hpM hp2 m
  · rw [ite_eq_right hli]
    by_cases hlj : l = j
    · subst hlj
      rw [ite_eq_left rfl, h2]
      exact hcard {y} x' 1 (singleton_subset_iff.2 hy.1) (card_singleton y) m
    · rw [ite_eq_right hlj]
      by_cases hlk : l = k
      · subst hlk
        rw [ite_eq_left rfl, h3]
        exact hcard {z} x'' 1 (singleton_subset_iff.2 hz.1) (card_singleton z) m
      · exfalso
        rcases lemma2_fin3_cover i j k l hij hik hjk with h | h | h
        exacts [hli h, hlj h, hlk h]

/-- **Step 4 of the proof of Lemma 2.** Distinct cases have disjoint sets of species, when the
parts `P_l` and the sets `M_m` are pairwise disjoint. -/
private theorem lemma2_disjoint_cfgOf {M P : Fin 3 → Finset X}
    (hM : ∀ m m', m ≠ m' → Disjoint (M m) (M m')) (hP : ∀ l l', l ≠ l' → Disjoint (P l) (P l'))
    {c c' : Equiv.Perm (Fin 3) × Fin 3} (hne : c ≠ c') :
    Disjoint (lemma2_cfgOf M P c) (lemma2_cfgOf M P c') := by
  rw [disjoint_left]
  intro s hs hs'
  unfold lemma2_cfgOf at hs hs'
  split_ifs at hs hs' with hv hv'
  · obtain ⟨h1, h2, h3⟩ := lemma2_code_parts c
    obtain ⟨h1', h2', h3'⟩ := lemma2_code_parts c'
    exact hne (lemma2_sigOf_inj c c' hv hv'
      ((lemma2_sig hM hP h1 h2 h3 hs).symm.trans (lemma2_sig hM hP h1' h2' h3' hs')))
  all_goals simp at hs hs'

/-- **Step 4 of the proof of Lemma 2, the sum.** The numbers of sets of species of the cases add up
to `QI_pro(P, M)`: `(S2)` rewritten as formula (3). -/
private theorem lemma2_sum_card {P₁ P₂ P₃ M₁ M₂ M₃ : Finset X}
    (hP : ∀ l l', l ≠ l' → Disjoint (![P₁, P₂, P₃] l) (![P₁, P₂, P₃] l')) :
    ∑ c : Equiv.Perm (Fin 3) × Fin 3, (#(lemma2_cfgOf ![M₁, M₂, M₃] ![P₁, P₂, P₃] c) : ℝ) =
      qiPro P₁ P₂ P₃ M₁ M₂ M₃ := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  unfold qiPro
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hcard : ∀ (A B C : Finset X) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      #(lemma2_cfg (A ∩ ![P₁, P₂, P₃] i) (B ∩ ![P₁, P₂, P₃] j) (C ∩ ![P₁, P₂, P₃] k)) =
        (#(A ∩ ![P₁, P₂, P₃] i)).choose 2 * #(B ∩ ![P₁, P₂, P₃] j) * #(C ∩ ![P₁, P₂, P₃] k) :=
    fun A B C i j k hij hik hjk => lemma2_card_cfg
      ((hP i j hij).mono inter_subset_right inter_subset_right)
      ((hP i k hik).mono inter_subset_right inter_subset_right)
      ((hP j k hjk).mono inter_subset_right inter_subset_right)
  rw [lemma2_cfgOf_zero, lemma2_cfgOf_one, lemma2_cfgOf_two, hcard _ _ _ _ _ _ h01 h02 h12,
    hcard _ _ _ _ _ _ h01.symm h12 h02]
  split_ifs with hlt
  · rw [hcard _ _ _ _ _ _ h01 h02 h12]
    push_cast
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    ring
  · push_cast [card_empty]
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    ring

end Configurations

namespace GeneTree

section Tree

omit [Fintype X]

variable {G : GeneTree X}

/-! ### The children of a node -/

private theorem lemma2_hier (hG : G.IsTagged) : IsHierarchy G.clusters := hG.binary.1

/-- The children of an internal node `U` of a tagged tree are its left and right children. -/
private theorem lemma2_childClusters (hG : G.IsTagged) {U : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h2 : 2 ≤ #U) :
    childClusters G.clusters U = {G.left U, G.right U} := by
  obtain ⟨hH, hcard⟩ := isBinaryHierarchy_iff_card_childClusters.1 hG.binary
  have hL := hG.left_mem U hU h2
  obtain ⟨B, C, hBC, hch⟩ := card_eq_two.1 (hcard U hU h2)
  have hsup := hH.sup_childClusters h2
  rw [hch, sup_insert, sup_singleton] at hsup
  have hdisj : Disjoint B C := hH.disjoint_of_mem_childClusters (hch ▸ mem_insert_self B {C})
    (hch ▸ mem_insert_of_mem (mem_singleton_self C)) hBC
  rw [hch] at hL ⊢
  rcases mem_insert.1 hL with h | h
  · have : U \ B = C := by
      rw [← hsup]
      exact union_sdiff_cancel_left hdisj
    rw [right, h, this]
  · rw [mem_singleton] at h
    have : U \ C = B := by
      rw [← hsup]
      exact union_sdiff_cancel_right hdisj
    rw [right, h, this, pair_comm]

/-- The left and right children of an internal node `U`: clusters strictly below `U`, disjoint,
covering `U`. -/
private theorem lemma2_node (hG : G.IsTagged) {U : Finset (Fin G.m)} (hU : U ∈ G.clusters)
    (h2 : 2 ≤ #U) :
    G.left U ∈ childClusters G.clusters U ∧ G.right U ∈ childClusters G.clusters U ∧
      Disjoint (G.left U) (G.right U) ∧ G.left U ≠ G.right U := by
  have hch := lemma2_childClusters hG hU h2
  have hL : G.left U ∈ childClusters G.clusters U := hch ▸ mem_insert_self _ _
  have hR : G.right U ∈ childClusters G.clusters U :=
    hch ▸ mem_insert_of_mem (mem_singleton_self _)
  have hdisj : Disjoint (G.left U) (G.right U) := disjoint_sdiff
  refine ⟨hL, hR, hdisj, fun h => ?_⟩
  obtain ⟨x, hx⟩ := (lemma2_hier hG).2.2.1 _ (mem_childClusters.1 hL).1
  exact disjoint_left.1 hdisj hx (h ▸ hx)

omit [DecidableEq X] in
/-- A gene of an internal node `U` is in its left or in its right child. -/
private theorem lemma2_mem_left_or_right {U : Finset (Fin G.m)} {x : Fin G.m} (hx : x ∈ U) :
    x ∈ G.left U ∨ x ∈ G.right U := by
  by_cases h : x ∈ G.left U
  · exact Or.inl h
  · exact Or.inr (mem_sdiff.2 ⟨hx, h⟩)

/-- A node below an internal node `U` is `U` or is below one of its children. -/
private theorem lemma2_subset_node (hG : G.IsTagged) {U V : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h2 : 2 ≤ #U) (hV : V ∈ G.clusters) (hVU : V ⊆ U) :
    V = U ∨ V ⊆ G.left U ∨ V ⊆ G.right U := by
  rcases hVU.eq_or_ssubset with h | h
  · exact Or.inl h
  · obtain ⟨C, hC, hVC⟩ := (lemma2_hier hG).exists_mem_childClusters_superset hV h
    rw [lemma2_childClusters hG hU h2, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact Or.inr (Or.inl hVC)
    · exact Or.inr (Or.inr hVC)

/-- A set of genes below a node `w` with genes in two different children of `w` has least common
ancestor `w`. -/
private theorem lemma2_lca_eq_of_children (hG : G.IsTagged) {w C₁ C₂ T : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hC₁ : C₁ ∈ childClusters G.clusters w)
    (hC₂ : C₂ ∈ childClusters G.clusters w) (hne : C₁ ≠ C₂) (hT : T ⊆ w) {x y : Fin G.m}
    (hxT : x ∈ T) (hx : x ∈ C₁) (hyT : y ∈ T) (hy : y ∈ C₂) : lca G.clusters T = w := by
  have hH := lemma2_hier hG
  refine (hH.lca_eq_iff ⟨x, hxT⟩).2 ⟨hw, hT, fun D hD hTD => ?_⟩
  rw [← hH.lca_pair_eq_of_mem_childClusters hw hC₁ hC₂ hne hx hy]
  exact lca_subset hD (insert_subset (hTD hxT) (singleton_subset_iff.2 (hTD hyT)))

/-- A set of genes made of a gene `d` outside a node `w` and of genes of `w`, one at least, has the
least common ancestor of `w` and `d`. -/
private theorem lemma2_lca_eq_insert (hG : G.IsTagged) {w T : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) {d x : Fin G.m} (hd : d ∉ w) (hdT : d ∈ T) (hxT : x ∈ T) (hx : x ∈ w)
    (hT : T ⊆ insert d w) : lca G.clusters T = lca G.clusters (insert d w) := by
  have hH := lemma2_hier hG
  refine Subset.antisymm (lca_mono _ hT) (lca_subset (hH.lca_mem ⟨x, hxT⟩) ?_)
  refine insert_subset (subset_lca _ _ hdT) ?_
  rcases hH.subset_or_subset_of_mem (hH.lca_mem ⟨x, hxT⟩) hw (subset_lca _ _ hxT) hx with h | h
  · exact absurd (h (subset_lca _ _ hdT)) hd
  · exact h

/-- The least common ancestor `U` of two genes `x ≠ y` is an internal node with `x` in one child
and `y` in the other. -/
private theorem lemma2_lca_pair (hG : G.IsTagged) {x y : Fin G.m} (hxy : x ≠ y) :
    lca G.clusters {x, y} ∈ G.clusters ∧ 2 ≤ #(lca G.clusters {x, y}) ∧
      ((x ∈ G.left (lca G.clusters {x, y}) ∧ y ∈ G.right (lca G.clusters {x, y})) ∨
        (x ∈ G.right (lca G.clusters {x, y}) ∧ y ∈ G.left (lca G.clusters {x, y}))) := by
  have hH := lemma2_hier hG
  set U := lca G.clusters {x, y} with hUdef
  have hU : U ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
  have hxU : x ∈ U := subset_lca _ _ (mem_insert_self _ _)
  have hyU : y ∈ U := subset_lca _ _ (mem_insert_of_mem (mem_singleton_self _))
  have h2 : 2 ≤ #U := by
    have := card_le_card (subset_lca G.clusters {x, y})
    rw [card_pair hxy] at this
    exact this
  obtain ⟨hL, hR, -, -⟩ := lemma2_node hG hU h2
  have hnot : ∀ C ∈ childClusters G.clusters U, ¬ (x ∈ C ∧ y ∈ C) := by
    rintro C hC ⟨hxC, hyC⟩
    have hsub : U ⊆ C :=
      lca_subset (mem_childClusters.1 hC).1 (insert_subset hxC (singleton_subset_iff.2 hyC))
    exact not_subset_of_ssubset (mem_childClusters.1 hC).2.1 hsub
  refine ⟨hU, h2, ?_⟩
  rcases lemma2_mem_left_or_right (G := G) hxU with hx | hx <;>
    rcases lemma2_mem_left_or_right (G := G) hyU with hy | hy
  · exact absurd ⟨hx, hy⟩ (hnot _ hL)
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact absurd ⟨hx, hy⟩ (hnot _ hR)

/-- An internal node `U` with genes of `Q` in both children, and not above all of `Q`, is an anchor
of `Q`. -/
private theorem lemma2_mem_anchors (hG : G.IsTagged) {U Q : Finset (Fin G.m)}
    (hU : U ∈ G.clusters) (h2 : 2 ≤ #U) {x y : Fin G.m} (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    (hxy : (x ∈ G.left U ∧ y ∈ G.right U) ∨ (x ∈ G.right U ∧ y ∈ G.left U)) (hQU : ¬ Q ⊆ U) :
    U ∈ G.anchors Q := by
  refine mem_filter.2 ⟨hU, hU, h2, fun C hC => ?_, hQU⟩
  rw [lemma2_childClusters hG hU h2, mem_insert, mem_singleton] at hC
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases hC with rfl | rfl
  · exact ⟨x, mem_inter.2 ⟨hx, hxQ⟩⟩
  · exact ⟨y, mem_inter.2 ⟨hy, hyQ⟩⟩
  · exact ⟨y, mem_inter.2 ⟨hy, hyQ⟩⟩
  · exact ⟨x, mem_inter.2 ⟨hx, hxQ⟩⟩

/-- The least common ancestor of two genes `x ≠ y` of `Q` that is not above all of `Q` is an anchor
of `Q`. -/
private theorem lemma2_lca_mem_anchors (hG : G.IsTagged) {Q : Finset (Fin G.m)} {x y : Fin G.m}
    (hxy : x ≠ y) (hxQ : x ∈ Q) (hyQ : y ∈ Q) (hQU : ¬ Q ⊆ lca G.clusters {x, y}) :
    lca G.clusters {x, y} ∈ G.anchors Q := by
  obtain ⟨hU, h2, hs⟩ := lemma2_lca_pair hG hxy
  exact lemma2_mem_anchors hG hU h2 hxQ hyQ hs hQU

/-- An anchor `U` of `Q` is the least common ancestor of the genes of `Q` below it, which are at
least two and not all of `Q`, and form a cluster of `G|Q`. -/
private theorem lemma2_anchor_trace (hG : G.IsTagged) {U Q : Finset (Fin G.m)}
    (hU : U ∈ G.anchors Q) :
    lca G.clusters (U ∩ Q) = U ∧ U ∩ Q ∈ G.restrict Q ∧ U ∩ Q ≠ Q ∧ 2 ≤ #(U ∩ Q) := by
  have hH := lemma2_hier hG
  obtain ⟨hUc, -, h2, hch, hQU⟩ := mem_filter.1 hU
  obtain ⟨hL, hR, hdisj, -⟩ := lemma2_node hG hUc h2
  obtain ⟨x, hx⟩ := hch _ hL
  obtain ⟨y, hy⟩ := hch _ hR
  rw [mem_inter] at hx hy
  have hxU : x ∈ U ∩ Q := mem_inter.2 ⟨(mem_childClusters.1 hL).2.1.subset hx.1, hx.2⟩
  have hyU : y ∈ U ∩ Q := mem_inter.2 ⟨(mem_childClusters.1 hR).2.1.subset hy.1, hy.2⟩
  have hxy : x ≠ y := fun h => disjoint_left.1 hdisj hx.1 (h ▸ hy.1)
  refine ⟨?_, ?_, fun h => hQU (h ▸ inter_subset_left), ?_⟩
  · have hsub : lca G.clusters (U ∩ Q) ⊆ U := lca_subset hUc inter_subset_left
    have hmem : lca G.clusters (U ∩ Q) ∈ G.clusters := hH.lca_mem ⟨x, hxU⟩
    rcases lemma2_subset_node hG hUc h2 hmem hsub with h | h | h
    · exact h
    · exact absurd (h (subset_lca _ _ hyU)) (disjoint_right.1 hdisj hy.1)
    · exact absurd (h (subset_lca _ _ hxU)) (disjoint_left.1 hdisj hx.1)
  · exact mem_image.2 ⟨U, mem_filter.2 ⟨hUc, ⟨x, hxU⟩⟩, rfl⟩
  · have := card_le_card (insert_subset hxU (singleton_subset_iff.2 hyU))
    rwa [card_pair hxy] at this

omit [DecidableEq X] in
/-- `PostBefore v u` fails when `u` is a nonempty set of genes below `v`. -/
private theorem lemma2_not_postBefore_of_subset {u v : Finset (Fin G.m)} (huv : u ⊆ v)
    (hu : u.Nonempty) : ¬ G.PostBefore v u := by
  rintro (h | ⟨W, -, -, hvW, huW⟩)
  · exact not_subset_of_ssubset h huv
  · obtain ⟨x, hx⟩ := hu
    exact (mem_sdiff.1 (huW hx)).2 (hvW (huv hx))

/-- `PostBefore v u` fails when `v` is below the right child and `u` below the left child of an
internal node `w`, both nonempty. -/
private theorem lemma2_not_postBefore_right_left (hG : G.IsTagged) {w u v : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hw2 : 2 ≤ #w) (hu : u ⊆ G.left w) (hv : v ⊆ G.right w)
    (hun : u.Nonempty) (hvn : v.Nonempty) : ¬ G.PostBefore v u := by
  have hH := lemma2_hier hG
  obtain ⟨hL, hR, hdisj, hne⟩ := lemma2_node hG hw hw2
  obtain ⟨x, hx⟩ := hun
  obtain ⟨y, hy⟩ := hvn
  rintro (h | ⟨W, hW, hW2, hvW, huW⟩)
  · exact disjoint_left.1 hdisj (hu (h.subset hy)) (hv hy)
  · have huW' : u ⊆ W := huW.trans sdiff_subset
    have hLW := (mem_childClusters.1 (hG.left_mem W hW hW2)).2.1.subset
    have hwW : w ⊆ W := by
      rw [← hH.lca_pair_eq_of_mem_childClusters hw hL hR hne (hu hx) (hv hy)]
      exact lca_subset hW (insert_subset (huW' hx) (singleton_subset_iff.2 (hLW (hvW hy))))
    rcases lemma2_subset_node hG hW hW2 hw hwW with h | h | h
    · subst h
      exact disjoint_left.1 hdisj (hvW hy) (hv hy)
    · exact (mem_sdiff.1 (huW hx)).2 (h ((mem_childClusters.1 hL).2.1.subset (hu hx)))
    · exact (mem_sdiff.1 (h ((mem_childClusters.1 hR).2.1.subset (hv hy)))).2 (hvW hy)

/-- Four elements of a set with four elements are pairwise distinct. -/
private theorem lemma2_ne_of_card_four {α : Type*} [DecidableEq α] {p q r s : α}
    (h : #({p, q, r, s} : Finset α) = 4) :
    p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  have h1 : p ∉ ({q, r, s} : Finset α) := fun hp => by
    rw [insert_eq_of_mem hp] at h
    have := card_le_three (a := q) (b := r) (c := s)
    omega
  rw [card_insert_of_notMem h1] at h
  have h2 : q ∉ ({r, s} : Finset α) := fun hq => by
    rw [insert_eq_of_mem hq] at h
    have := card_le_two (a := r) (b := s)
    omega
  rw [card_insert_of_notMem h2] at h
  have h3 : r ∉ ({s} : Finset α) := fun hr => by
    rw [insert_eq_of_mem hr] at h
    simp at h
  simp only [mem_insert, mem_singleton, not_or] at h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩

/-- `{a, b, c, d} = {c, d, a, b}`. -/
private theorem lemma2_swap_pairs {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {c, d, a, b} := by
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

/-- The species of four genes. -/
private theorem lemma2_species_four (a b c d : Fin G.m) :
    G.species {a, b, c, d} = {G.label a, G.label b, G.label c, G.label d} := by
  simp [species, image_insert]

/-- Four genes in four species form a quartet. -/
private theorem lemma2_card_four {a b c d : Fin G.m} (h4 : #(G.species {a, b, c, d}) = 4) :
    #({a, b, c, d} : Finset (Fin G.m)) = 4 :=
  le_antisymm card_le_four (h4 ▸ card_image_le)

/-- **Step 1 of the proof of Lemma 2.** The species `α(w)` of a node `w` and its outer species `M₃`
are disjoint: a gene `z` outside `w` whose least common ancestor `y` with `w` is a speciation is
below the child of `y` that does not contain `w`, and the species below the two children of `y` are
disjoint. -/
private theorem lemma2_disjoint_outerSpecies [Fintype X] (hG : G.IsTagged)
    {w : Finset (Fin G.m)} (hw : w ∈ G.clusters) : Disjoint (G.species w) (G.outerSpecies w) := by
  have hH := lemma2_hier hG
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
  obtain ⟨z, hz, hzx⟩ := mem_image.1 hx'
  obtain ⟨hzw, hspec⟩ := (mem_filter.1 hz).2
  have hyc : G.lcaOf (insert z w) ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
  have hwy : w ⊆ G.lcaOf (insert z w) := (subset_insert _ _).trans (subset_lca _ _)
  have hzy : z ∈ G.lcaOf (insert z w) := subset_lca _ _ (mem_insert_self _ _)
  have hy2 : 2 ≤ #(G.lcaOf (insert z w)) := by
    show 2 ≤ #(lca G.clusters (insert z w))
    have := card_le_card (subset_lca G.clusters (insert z w))
    rw [card_insert_of_notMem hzw] at this
    have : 0 < #w := card_pos.2 ⟨g, hg⟩
    omega
  have hdisj := hG.disjoint_of_spec _ hyc hy2 hspec
  obtain ⟨hL, hR, -, -⟩ := lemma2_node hG hyc hy2
  have hnot : ∀ C ∈ childClusters G.clusters (G.lcaOf (insert z w)), w ⊆ C → z ∉ C :=
    fun C hC hwC hzC => not_subset_of_ssubset (mem_childClusters.1 hC).2.1
      (lca_subset (mem_childClusters.1 hC).1 (insert_subset hzC hwC))
  rcases lemma2_subset_node hG hyc hy2 hw hwy with h | h | h
  · exact hzw (h ▸ hzy)
  · have hzR : z ∈ G.right (G.lcaOf (insert z w)) := mem_sdiff.2 ⟨hzy, hnot _ hL h⟩
    exact disjoint_left.1 hdisj (mem_image_of_mem _ (h hg)) (hzx ▸ mem_image_of_mem _ hzR)
  · have hzL : z ∈ G.left (G.lcaOf (insert z w)) := by
      rcases lemma2_mem_left_or_right (G := G) hzy with h' | h'
      · exact h'
      · exact absurd h' (hnot _ hR h)
    exact disjoint_left.1 hdisj (hzx ▸ mem_image_of_mem _ hzL) (mem_image_of_mem _ (h hg))

end Tree

variable {G : GeneTree X}

omit [Fintype X] in
/-- **Step 3 of the proof of Lemma 2, balanced quartets.** Two genes `a, b` below the left child of
`w` and two genes `c, d` below its right child, in four species, with `α(a), α(b)` in one part of
`P` and every part of `P` meeting the four species, form a quartet `Q →^w P`: its anchors are the
least common ancestors of `a, b` and of `c, d`, the first in postorder is the one of `a, b`, and the
least common ancestor of any three of its genes is the speciation `w`. -/
private theorem lemma2_mapsLeft_balanced (hG : G.IsTagged) {w : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hw2 : 2 ≤ #w) (hs : G.spec w = true) {P : Finset (Finset X)}
    {a b c d : Fin G.m} (ha : a ∈ G.left w) (hb : b ∈ G.left w) (hc : c ∈ G.right w)
    (hd : d ∈ G.right w) (h4 : #(G.species {a, b, c, d}) = 4) {B : Finset X} (hB : B ∈ P)
    (haB : G.label a ∈ B) (hbB : G.label b ∈ B) (hcan : CanAnchor P (G.species {a, b, c, d})) :
    G.MapsLeft w P {a, b, c, d} := by
  obtain ⟨hL, hR, hdisj, hne⟩ := lemma2_node hG hw hw2
  have hLc := (mem_childClusters.1 hL).1
  have hRc := (mem_childClusters.1 hR).1
  have hLw := (mem_childClusters.1 hL).2.1.subset
  have hRw := (mem_childClusters.1 hR).2.1.subset
  have hQ4 := lemma2_card_four h4
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := lemma2_ne_of_card_four hQ4
  have haQ : a ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hbQ : b ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hcQ : c ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hdQ : d ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have huL : lca G.clusters {a, b} ⊆ G.left w :=
    lca_subset hLc (insert_subset ha (singleton_subset_iff.2 hb))
  have hvR : lca G.clusters {c, d} ⊆ G.right w :=
    lca_subset hRc (insert_subset hc (singleton_subset_iff.2 hd))
  have hau : a ∈ lca G.clusters {a, b} := subset_lca _ _ (mem_insert_self _ _)
  have hcv : c ∈ lca G.clusters {c, d} := subset_lca _ _ (mem_insert_self _ _)
  have hcu : c ∉ lca G.clusters {a, b} := fun h => disjoint_left.1 hdisj (huL h) hc
  have hdu : d ∉ lca G.clusters {a, b} := fun h => disjoint_left.1 hdisj (huL h) hd
  have hav : a ∉ lca G.clusters {c, d} := fun h => disjoint_left.1 hdisj ha (hvR h)
  have hu := lemma2_lca_mem_anchors hG hab haQ hbQ (fun h => hcu (h hcQ))
  have hv := lemma2_lca_mem_anchors hG hcd hcQ hdQ (fun h => hav (h haQ))
  have huv : lca G.clusters {a, b} ≠ lca G.clusters {c, d} := fun h => hav (h ▸ hau)
  have hanch : G.anchors {a, b, c, d} = {lca G.clusters {a, b}, lca G.clusters {c, d}} :=
    (eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.2 hv))
      (by rw [card_anchors hG hQ4, card_pair huv])).symm
  refine ⟨⟨hQ4, h4, fun T hT hT3 => ?_⟩, ?_, hcan, lca G.clusters {a, b},
    hanch ▸ mem_insert_self _ _, ?_, B, hB, ?_⟩
  · obtain ⟨x, hxT, hxL⟩ : ∃ x ∈ T, x ∈ G.left w := by
      by_contra hcon
      push Not at hcon
      have hsub : T ⊆ {c, d} := fun t ht => by
        have := hT ht
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl
        · exact absurd ha (hcon _ ht)
        · exact absurd hb (hcon _ ht)
        · simp
        · simp
      have := (card_le_card hsub).trans card_le_two
      omega
    obtain ⟨y, hyT, hyR⟩ : ∃ y ∈ T, y ∈ G.right w := by
      by_contra hcon
      push Not at hcon
      have hsub : T ⊆ {a, b} := fun t ht => by
        have := hT ht
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hc (hcon _ ht)
        · exact absurd hd (hcon _ ht)
      have := (card_le_card hsub).trans card_le_two
      omega
    have hTw : T ⊆ w := fun t ht => by
      have := hT ht
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl
      exacts [hLw ha, hLw hb, hRw hc, hRw hd]
    show G.spec (lca G.clusters T) = true
    rw [lemma2_lca_eq_of_children hG hw hL hR hne hTw hxT hxL hyT hyR]
    exact hs
  · unfold anchorLCA
    simp only [hanch, sup_insert, sup_singleton, id_eq]
    exact lemma2_lca_eq_of_children hG hw hL hR hne (union_subset (huL.trans hLw) (hvR.trans hRw))
      (mem_union_left _ hau) (huL hau) (mem_union_right _ hcv) (hvR hcv)
  · intro v' hv' hne'
    rw [hanch, mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · exact absurd rfl hne'
    · exact Or.inr ⟨w, hw, hw2, huL, hvR⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
    obtain ⟨hgQ, hgu⟩ := mem_inter.1 hg
    simp only [mem_insert, mem_singleton] at hgQ
    rcases hgQ with rfl | rfl | rfl | rfl
    exacts [haB, hbB, absurd hgu hcu, absurd hgu hdu]

omit [Fintype X] in
/-- **Step 3 of the proof of Lemma 2, unbalanced quartets.** Two genes `a, b` below one child `C₁`
of `w`, a gene `c` below the other child `C₂`, and a gene `d` outside `w` whose least common
ancestor with `w` is a speciation, in four species, with `α(a), α(b)` in one part of `P` and every
part of `P` meeting the four species, form a quartet `Q →^w P`: its anchors are the least common
ancestor of `a, b` and `w`, the first in postorder is the one of `a, b`, and the least common
ancestor of any three of its genes is `w` or the least common ancestor of `w` and `d`. -/
private theorem lemma2_mapsLeft_unbalanced (hG : G.IsTagged) {w : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hw2 : 2 ≤ #w) (hs : G.spec w = true) {P : Finset (Finset X)}
    {C₁ C₂ : Finset (Fin G.m)}
    (hC : (C₁ = G.left w ∧ C₂ = G.right w) ∨ (C₁ = G.right w ∧ C₂ = G.left w))
    {a b c d : Fin G.m} (ha : a ∈ C₁) (hb : b ∈ C₁) (hc : c ∈ C₂) (hd : d ∉ w)
    (hds : G.spec (G.lcaOf (insert d w)) = true) (h4 : #(G.species {a, b, c, d}) = 4)
    {B : Finset X} (hB : B ∈ P) (haB : G.label a ∈ B) (hbB : G.label b ∈ B)
    (hcan : CanAnchor P (G.species {a, b, c, d})) :
    G.MapsLeft w P {a, b, c, d} := by
  obtain ⟨hL, hR, hdisj, hne⟩ := lemma2_node hG hw hw2
  obtain ⟨hC₁, hC₂, hdisj', hne'⟩ : C₁ ∈ childClusters G.clusters w ∧
      C₂ ∈ childClusters G.clusters w ∧ Disjoint C₁ C₂ ∧ C₁ ≠ C₂ := by
    rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hL, hR, hdisj, hne⟩
    · exact ⟨hR, hL, hdisj.symm, hne.symm⟩
  have hC₁w := (mem_childClusters.1 hC₁).2.1
  have hC₂w := (mem_childClusters.1 hC₂).2.1.subset
  have hQ4 := lemma2_card_four h4
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := lemma2_ne_of_card_four hQ4
  have haQ : a ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hbQ : b ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hcQ : c ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have hdQ : d ∈ ({a, b, c, d} : Finset (Fin G.m)) := by simp
  have huC : lca G.clusters {a, b} ⊆ C₁ :=
    lca_subset (mem_childClusters.1 hC₁).1 (insert_subset ha (singleton_subset_iff.2 hb))
  have hcu : c ∉ lca G.clusters {a, b} := fun h => disjoint_left.1 hdisj' (huC h) hc
  have hdu : d ∉ lca G.clusters {a, b} := fun h => hd (hC₁w.subset (huC h))
  have hu := lemma2_lca_mem_anchors hG hab haQ hbQ (fun h => hcu (h hcQ))
  have hwA : w ∈ G.anchors {a, b, c, d} := by
    refine lemma2_mem_anchors hG hw hw2 haQ hcQ ?_ (fun h => hd (h hdQ))
    rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hc⟩
    · exact Or.inr ⟨ha, hc⟩
  have huw : lca G.clusters {a, b} ≠ w := fun h => hcu (h ▸ hC₂w hc)
  have hanch : G.anchors {a, b, c, d} = {lca G.clusters {a, b}, w} :=
    (eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.2 hwA))
      (by rw [card_anchors hG hQ4, card_pair huw])).symm
  have hTw : ∀ t ∈ ({a, b, c} : Finset (Fin G.m)), t ∈ w := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [hC₁w.subset ha, hC₁w.subset hb, hC₂w hc]
  refine ⟨⟨hQ4, h4, fun T hT hT3 => ?_⟩, ?_, hcan, lca G.clusters {a, b},
    hanch ▸ mem_insert_self _ _, ?_, B, hB, ?_⟩
  · show G.spec (lca G.clusters T) = true
    by_cases hdT : d ∈ T
    · obtain ⟨x, hxT, hxd⟩ := exists_mem_ne (by omega : 1 < #T) d
      have hxw : x ∈ w := by
        have := hT hxT
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h | h
        · exact h ▸ hTw a (by simp)
        · exact h ▸ hTw b (by simp)
        · exact h ▸ hTw c (by simp)
        · exact absurd h hxd
      have hTd : T ⊆ insert d w := fun t ht => by
        have := hT ht
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl
        · exact mem_insert_of_mem (hTw _ (by simp))
        · exact mem_insert_of_mem (hTw _ (by simp))
        · exact mem_insert_of_mem (hTw _ (by simp))
        · exact mem_insert_self _ _
      rw [lemma2_lca_eq_insert hG hw hd hdT hxT hxw hTd]
      exact hds
    · have hsub : T ⊆ {a, b, c} := fun t ht => by
        have := hT ht
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd ht hdT
      have hTe : T = {a, b, c} := eq_of_subset_of_card_le hsub (hT3 ▸ card_le_three)
      subst hTe
      rw [lemma2_lca_eq_of_children hG hw hC₁ hC₂ hne' hTw (by simp) ha (by simp) hc]
      exact hs
  · unfold anchorLCA
    simp only [hanch, sup_insert, sup_singleton, id_eq,
      union_eq_right.2 (huC.trans hC₁w.subset)]
    exact lca_of_mem hw
  · intro v' hv' hne''
    rw [hanch, mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · exact absurd rfl hne''
    · exact Or.inl ((huC.trans hC₁w.subset).ssubset_of_ne huw)
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
    obtain ⟨hgQ, hgu⟩ := mem_inter.1 hg
    simp only [mem_insert, mem_singleton] at hgQ
    rcases hgQ with rfl | rfl | rfl | rfl
    exacts [haB, hbB, absurd hgu hcu, absurd hgu hdu]

omit [Fintype X] in
/-- **Step 2 of the proof of Lemma 2.** A quartet `Q →^w P` is `{a, b, c, d}` with `α(a), α(b)` in
one part of `P`, and is either balanced, with `a, b` below the left child of `w` and `c, d` below
its right child, or unbalanced, with `a, b` below one child of `w`, `c` below the other, and `d`
outside `w` with a speciation as least common ancestor with `w`. The genes `a, b` are those below
the anchor of `Q` that comes first in postorder. -/
private theorem lemma2_shape (hG : G.IsTagged) {w : Finset (Fin G.m)} (hw : w ∈ G.clusters)
    (hw2 : 2 ≤ #w) {P : Finset (Finset X)} {Q : Finset (Fin G.m)} (h : G.MapsLeft w P Q) :
    ∃ a b c d, Q = {a, b, c, d} ∧ (∃ B ∈ P, G.label a ∈ B ∧ G.label b ∈ B) ∧
      ((a ∈ G.left w ∧ b ∈ G.left w ∧ c ∈ G.right w ∧ d ∈ G.right w) ∨
        (((a ∈ G.left w ∧ b ∈ G.left w ∧ c ∈ G.right w) ∨
            (a ∈ G.right w ∧ b ∈ G.right w ∧ c ∈ G.left w)) ∧
          d ∉ w ∧ G.spec (G.lcaOf (insert d w)) = true)) := by
  have hH := lemma2_hier hG
  obtain ⟨hSQ, hlca, -, u', hu', hpost, B, hB, hBsub⟩ := h
  obtain ⟨hL, hR, hdisj, hne⟩ := lemma2_node hG hw hw2
  have hLw := (mem_childClusters.1 hL).2.1
  have hRw := (mem_childClusters.1 hR).2.1
  have hQ4 := hSQ.1
  have hlabel : ∀ g ∈ Q ∩ u', G.label g ∈ B := fun g hg => hBsub (mem_image_of_mem _ hg)
  rcases topologies hG hQ4 with ⟨-, a, b, c, d, rfl, hres⟩ | ⟨-, a, b, c, d, rfl, hres⟩
  · -- the unbalanced topology `(((a, b), c), d)`
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := lemma2_ne_of_card_four hQ4
    have htr : ∀ U ∈ G.anchors {a, b, c, d},
        U = lca G.clusters {a, b} ∨ U = lca G.clusters {a, b, c} := by
      intro U hU
      obtain ⟨hlcaU, hmem, hneQ, h2⟩ := lemma2_anchor_trace hG hU
      rw [hres] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · exact absurd h hneQ
      · exact Or.inr (by rw [← hlcaU, h])
      · exact Or.inl (by rw [← hlcaU, h])
      all_goals (rw [h] at h2; simp at h2)
    have hanch : G.anchors {a, b, c, d} = {lca G.clusters {a, b}, lca G.clusters {a, b, c}} := by
      refine eq_of_subset_of_card_le (fun U hU => ?_) ?_
      · rcases htr U hU with rfl | rfl <;> simp
      · rw [card_anchors hG hQ4]
        exact card_le_two
    have huv : lca G.clusters {a, b} ≠ lca G.clusters {a, b, c} := by
      intro h
      have := card_anchors hG hQ4
      rw [hanch, h] at this
      simp at this
    have huv' : lca G.clusters {a, b} ⊆ lca G.clusters {a, b, c} :=
      lca_mono _ (insert_subset_insert _ (by simp))
    have huc : lca G.clusters {a, b} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
    have hvc : lca G.clusters {a, b, c} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
    have hvw : lca G.clusters {a, b, c} = w := by
      rw [← hlca]
      unfold anchorLCA
      simp only [hanch, sup_insert, sup_singleton, id_eq, union_eq_right.2 huv']
      exact (lca_of_mem hvc).symm
    rw [hvw] at hanch huv huv'
    have habcw : ({a, b, c} : Finset (Fin G.m)) ⊆ w := hvw ▸ subset_lca _ _
    have haw : a ∈ w := habcw (by simp)
    have hbw : b ∈ w := habcw (by simp)
    have hcw : c ∈ w := habcw (by simp)
    have hdw : d ∉ w := by
      intro hdw
      have hwA : w ∈ G.anchors {a, b, c, d} := hanch ▸ mem_insert_of_mem (mem_singleton_self _)
      refine (mem_filter.1 hwA).2.2.2.2 fun g hg => ?_
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [haw, hbw, hcw, hdw]
    have hau : a ∈ lca G.clusters {a, b} := subset_lca _ _ (by simp)
    have hbu : b ∈ lca G.clusters {a, b} := subset_lca _ _ (by simp)
    have hcu : c ∉ lca G.clusters {a, b} := by
      intro hcu
      refine huv (Subset.antisymm huv' ?_)
      rw [← hvw]
      exact lca_subset huc (by
        intro g hg
        simp only [mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        exacts [hau, hbu, hcu])
    have hspec : G.spec (G.lcaOf (insert d w)) = true := by
      have h3 : #({a, b, d} : Finset (Fin G.m)) = 3 := card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩
      have := hSQ.2.2 {a, b, d} (by intro g hg; simp only [mem_insert, mem_singleton] at hg ⊢; tauto) h3
      rwa [lcaOf, lemma2_lca_eq_insert hG hw hdw (by simp) (by simp : a ∈ ({a, b, d} : Finset _)) haw
        (by
          intro g hg
          simp only [mem_insert, mem_singleton] at hg
          rcases hg with rfl | rfl | rfl
          exacts [mem_insert_of_mem haw, mem_insert_of_mem hbw, mem_insert_self _ _])] at this
    have hu'eq : u' = lca G.clusters {a, b} := by
      rw [hanch, mem_insert, mem_singleton] at hu'
      rcases hu' with h | h
      · exact h
      · subst h
        exact absurd (hpost _ (hanch ▸ mem_insert_self _ _) huv)
          (lemma2_not_postBefore_of_subset huv' ⟨a, hau⟩)
    subst hu'eq
    have haB := hlabel a (mem_inter.2 ⟨by simp, hau⟩)
    have hbB := hlabel b (mem_inter.2 ⟨by simp, hbu⟩)
    refine ⟨a, b, c, d, rfl, ⟨B, hB, haB, hbB⟩, Or.inr ⟨?_, hdw, hspec⟩⟩
    rcases lemma2_subset_node hG hw hw2 huc huv' with h | h | h
    · exact absurd h huv
    · refine Or.inl ⟨h hau, h hbu, ?_⟩
      rcases lemma2_mem_left_or_right (G := G) hcw with hc | hc
      · have hsub : lca G.clusters {a, b, c} ⊆ G.left w :=
          lca_subset (mem_childClusters.1 hL).1 (by
            intro g hg
            simp only [mem_insert, mem_singleton] at hg
            rcases hg with rfl | rfl | rfl
            exacts [h hau, h hbu, hc])
        rw [hvw] at hsub
        exact absurd hsub (not_subset_of_ssubset hLw)
      · exact hc
    · refine Or.inr ⟨h hau, h hbu, ?_⟩
      rcases lemma2_mem_left_or_right (G := G) hcw with hc | hc
      · exact hc
      · have hsub : lca G.clusters {a, b, c} ⊆ G.right w :=
          lca_subset (mem_childClusters.1 hR).1 (by
            intro g hg
            simp only [mem_insert, mem_singleton] at hg
            rcases hg with rfl | rfl | rfl
            exacts [h hau, h hbu, hc])
        rw [hvw] at hsub
        exact absurd hsub (not_subset_of_ssubset hRw)
  · -- the balanced topology `((a, b), (c, d))`
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := lemma2_ne_of_card_four hQ4
    have htr : ∀ U ∈ G.anchors {a, b, c, d},
        (U = lca G.clusters {a, b} ∧ U ∩ {a, b, c, d} = {a, b}) ∨
          (U = lca G.clusters {c, d} ∧ U ∩ {a, b, c, d} = {c, d}) := by
      intro U hU
      obtain ⟨hlcaU, hmem, hneQ, h2⟩ := lemma2_anchor_trace hG hU
      rw [hres] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · exact absurd h hneQ
      · exact Or.inl ⟨by rw [← hlcaU, h], h⟩
      · exact Or.inr ⟨by rw [← hlcaU, h], h⟩
      all_goals (rw [h] at h2; simp at h2)
    have hanch : G.anchors {a, b, c, d} = {lca G.clusters {a, b}, lca G.clusters {c, d}} := by
      refine eq_of_subset_of_card_le (fun U hU => ?_) ?_
      · rcases htr U hU with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      · rw [card_anchors hG hQ4]
        exact card_le_two
    have huv : lca G.clusters {a, b} ≠ lca G.clusters {c, d} := by
      intro h
      have := card_anchors hG hQ4
      rw [hanch, h] at this
      simp at this
    have hu : lca G.clusters {a, b} ∈ G.anchors {a, b, c, d} := hanch ▸ mem_insert_self _ _
    have hv : lca G.clusters {c, d} ∈ G.anchors {a, b, c, d} :=
      hanch ▸ mem_insert_of_mem (mem_singleton_self _)
    have hau : a ∈ lca G.clusters {a, b} := subset_lca _ _ (by simp)
    have hbu : b ∈ lca G.clusters {a, b} := subset_lca _ _ (by simp)
    have hcv : c ∈ lca G.clusters {c, d} := subset_lca _ _ (by simp)
    have hdv : d ∈ lca G.clusters {c, d} := subset_lca _ _ (by simp)
    have hcu : c ∉ lca G.clusters {a, b} := by
      intro hcu
      rcases htr _ hu with ⟨-, h⟩ | ⟨-, h⟩
      · have : c ∈ lca G.clusters {a, b} ∩ {a, b, c, d} := mem_inter.2 ⟨hcu, by simp⟩
        rw [h] at this
        simp [hac.symm, hbc.symm] at this
      · have : a ∈ lca G.clusters {a, b} ∩ {a, b, c, d} := mem_inter.2 ⟨hau, by simp⟩
        rw [h] at this
        simp [hac, had] at this
    have hdu : d ∉ lca G.clusters {a, b} := by
      intro hdu
      rcases htr _ hu with ⟨-, h⟩ | ⟨-, h⟩
      · have : d ∈ lca G.clusters {a, b} ∩ {a, b, c, d} := mem_inter.2 ⟨hdu, by simp⟩
        rw [h] at this
        simp [had.symm, hbd.symm] at this
      · have : a ∈ lca G.clusters {a, b} ∩ {a, b, c, d} := mem_inter.2 ⟨hau, by simp⟩
        rw [h] at this
        simp [hac, had] at this
    have hav : a ∉ lca G.clusters {c, d} := by
      intro hav
      rcases htr _ hv with ⟨-, h⟩ | ⟨-, h⟩
      · have : c ∈ lca G.clusters {c, d} ∩ {a, b, c, d} := mem_inter.2 ⟨hcv, by simp⟩
        rw [h] at this
        simp [hac.symm, hbc.symm] at this
      · have : a ∈ lca G.clusters {c, d} ∩ {a, b, c, d} := mem_inter.2 ⟨hav, by simp⟩
        rw [h] at this
        simp [hac, had] at this
    have huc : lca G.clusters {a, b} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
    have hvc : lca G.clusters {c, d} ∈ G.clusters := hH.lca_mem (insert_nonempty _ _)
    have hwuv : lca G.clusters (lca G.clusters {a, b} ∪ lca G.clusters {c, d}) = w := by
      rw [← hlca]
      unfold anchorLCA
      simp only [hanch, sup_insert, sup_singleton, id_eq]
    have huw : lca G.clusters {a, b} ⊆ w := hwuv ▸ subset_union_left.trans (subset_lca _ _)
    have hvw : lca G.clusters {c, d} ⊆ w := hwuv ▸ subset_union_right.trans (subset_lca _ _)
    have hsame : ∀ C ∈ childClusters G.clusters w,
        ¬ (lca G.clusters {a, b} ⊆ C ∧ lca G.clusters {c, d} ⊆ C) := by
      rintro C hC ⟨h1, h2⟩
      refine not_subset_of_ssubset (mem_childClusters.1 hC).2.1 ?_
      rw [← hwuv]
      exact lca_subset (mem_childClusters.1 hC).1 (union_subset h1 h2)
    have hu'' : u' = lca G.clusters {a, b} ∨ u' = lca G.clusters {c, d} := by
      rw [hanch, mem_insert, mem_singleton] at hu'
      exact hu'
    rcases lemma2_subset_node hG hw hw2 huc huw with hu1 | hu1 | hu1
    · exact absurd (hu1 ▸ hvw hcv) hcu
    · rcases lemma2_subset_node hG hw hw2 hvc hvw with hv1 | hv1 | hv1
      · exact absurd (hv1 ▸ huw hau) hav
      · exact absurd ⟨hu1, hv1⟩ (hsame _ hL)
      · have hu'eq : u' = lca G.clusters {a, b} := by
          rcases hu'' with h | h
          · exact h
          · subst h
            exact absurd (hpost _ hu huv)
              (lemma2_not_postBefore_right_left hG hw hw2 hu1 hv1 ⟨a, hau⟩ ⟨c, hcv⟩)
        subst hu'eq
        exact ⟨a, b, c, d, rfl, ⟨B, hB, hlabel a (mem_inter.2 ⟨by simp, hau⟩),
          hlabel b (mem_inter.2 ⟨by simp, hbu⟩)⟩, Or.inl ⟨hu1 hau, hu1 hbu, hv1 hcv, hv1 hdv⟩⟩
    · rcases lemma2_subset_node hG hw hw2 hvc hvw with hv1 | hv1 | hv1
      · exact absurd (hv1 ▸ huw hau) hav
      · have hu'eq : u' = lca G.clusters {c, d} := by
          rcases hu'' with h | h
          · subst h
            exact absurd (hpost _ hv huv.symm)
              (lemma2_not_postBefore_right_left hG hw hw2 hv1 hu1 ⟨c, hcv⟩ ⟨a, hau⟩)
          · exact h
        subst hu'eq
        refine ⟨c, d, a, b, lemma2_swap_pairs a b c d, ⟨B, hB, hlabel c (mem_inter.2 ⟨by simp, hcv⟩),
          hlabel d (mem_inter.2 ⟨by simp, hdv⟩)⟩, Or.inl ⟨hv1 hcv, hv1 hdv, hu1 hau, hu1 hbu⟩⟩
      · exact absurd ⟨hu1, hv1⟩ (hsame _ hR)

/-! ### The parts of the tripartition and the sets of `M_w` -/

/-- The parts of a tripartition are pairwise disjoint. -/
private theorem lemma2_parts_disjoint {P₁ P₂ P₃ : Finset X} (hP : IsTripartition P₁ P₂ P₃) :
    ∀ l l' : Fin 3, l ≠ l' → Disjoint (![P₁, P₂, P₃] l) (![P₁, P₂, P₃] l') := by
  have h12 := hP.disjoint₁₂
  have h13 := hP.disjoint₁₃
  have h23 := hP.disjoint₂₃
  intro l l' h
  fin_cases l <;> fin_cases l' <;> simp at h ⊢
  exacts [h12, h13, h12.symm, h23, h13.symm, h23.symm]

/-- Every species is in a part of a tripartition. -/
private theorem lemma2_cover {P₁ P₂ P₃ : Finset X} (hP : IsTripartition P₁ P₂ P₃) (x : X) :
    ∃ l : Fin 3, x ∈ ![P₁, P₂, P₃] l := by
  have : x ∈ P₁ ∪ P₂ ∪ P₃ := hP.cover ▸ mem_univ x
  rw [mem_union, mem_union] at this
  rcases this with (h | h) | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

omit [Fintype X] in
private theorem lemma2_mem_parts {P₁ P₂ P₃ B : Finset X} :
    B ∈ ({P₁, P₂, P₃} : Finset (Finset X)) ↔ ∃ l : Fin 3, B = ![P₁, P₂, P₃] l := by
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨l, rfl⟩
    fin_cases l <;> simp

omit [Fintype X] in
private theorem lemma2_canAnchor_iff {P₁ P₂ P₃ s : Finset X} :
    CanAnchor {P₁, P₂, P₃} s ↔ ∀ l : Fin 3, (![P₁, P₂, P₃] l ∩ s).Nonempty := by
  constructor
  · intro h l
    exact h _ (lemma2_mem_parts.2 ⟨l, rfl⟩)
  · intro h B hB
    obtain ⟨l, rfl⟩ := lemma2_mem_parts.1 hB
    exact h l

/-- **Step 1 of the proof of Lemma 2.** `M₁ = α(w₁)`, `M₂ = α(w₂)` and `M₃` are pairwise disjoint:
`M₁ ∩ M₂ = ∅` since `w` is a speciation, and `M₃` is disjoint from `α(w) = M₁ ∪ M₂`
(`lemma2_disjoint_outerSpecies`). -/
private theorem lemma2_sets_disjoint (hG : G.IsTagged) {w : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hw2 : 2 ≤ #w) (hs : G.spec w = true) :
    ∀ m m' : Fin 3, m ≠ m' →
      Disjoint (![G.species (G.left w), G.species (G.right w), G.outerSpecies w] m)
        (![G.species (G.left w), G.species (G.right w), G.outerSpecies w] m') := by
  have h12 := hG.disjoint_of_spec w hw hw2 hs
  have hout := lemma2_disjoint_outerSpecies hG hw
  obtain ⟨hL, hR, -, -⟩ := lemma2_node hG hw hw2
  have h13 : Disjoint (G.species (G.left w)) (G.outerSpecies w) :=
    hout.mono_left (image_subset_image (mem_childClusters.1 hL).2.1.subset)
  have h23 : Disjoint (G.species (G.right w)) (G.outerSpecies w) :=
    hout.mono_left (image_subset_image (mem_childClusters.1 hR).2.1.subset)
  intro m m' h
  fin_cases m <;> fin_cases m' <;> simp at h ⊢
  exacts [h12, h13, h12.symm, h23, h13.symm, h23.symm]

/-! ### The count -/

/-- **Step 2 of the proof of Lemma 2, in species.** The species of a quartet `Q →^w P` form a set of
species of one of the cases: balanced, `α(a), α(b) ∈ M₁ ∩ P_i`, `α(c), α(d)` in `M₂` and in the two
other parts; or unbalanced, `α(a), α(b) ∈ M_x ∩ P_i`, `α(c)` in `M_{3-x}` and `α(d)` in `M₃`, in
the two other parts. -/
private theorem lemma2_exists_cfgOf (hG : G.IsTagged) {w : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hw2 : 2 ≤ #w) {P₁ P₂ P₃ : Finset X} (hP : IsTripartition P₁ P₂ P₃)
    {Q : Finset (Fin G.m)} (h : G.MapsLeft w {P₁, P₂, P₃} Q) :
    ∃ c, G.species Q ∈ lemma2_cfgOf
      ![G.species (G.left w), G.species (G.right w), G.outerSpecies w] ![P₁, P₂, P₃] c := by
  have hPd := lemma2_parts_disjoint hP
  have h4 := h.1.2.1
  have hcan := h.2.2.1
  obtain ⟨a, b, c, d, rfl, ⟨B, hB, haB, hbB⟩, hshape⟩ := lemma2_shape hG hw hw2 h
  rw [lemma2_species_four] at h4 hcan ⊢
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := lemma2_ne_of_card_four h4
  obtain ⟨i, rfl⟩ := lemma2_mem_parts.1 hB
  obtain ⟨j, hj⟩ := lemma2_cover hP (G.label c)
  obtain ⟨k, hk⟩ := lemma2_cover hP (G.label d)
  have heq : ∀ {y : X} {l l' : Fin 3}, y ∈ ![P₁, P₂, P₃] l → y ∈ ![P₁, P₂, P₃] l' → l = l' :=
    fun hy hy' => by_contra fun hne => disjoint_left.1 (hPd _ _ hne) hy hy'
  have hall : ∀ l, l = i ∨ l = j ∨ l = k := by
    intro l
    obtain ⟨y, hy⟩ := lemma2_canAnchor_iff.1 hcan l
    rw [mem_inter, mem_insert, mem_insert, mem_insert, mem_singleton] at hy
    rcases hy with ⟨hyl, rfl | rfl | rfl | rfl⟩
    · exact Or.inl (heq hyl haB)
    · exact Or.inl (heq hyl hbB)
    · exact Or.inr (Or.inl (heq hyl hj))
    · exact Or.inr (Or.inr (heq hyl hk))
  obtain ⟨hij, hik, hjk⟩ := lemma2_fin3_distinct i j k hall
  have hp2 : #({G.label a, G.label b} : Finset X) = 2 := card_pair hab
  have hsp : ∀ {g : Fin G.m} {A : Finset (Fin G.m)} {l : Fin 3}, g ∈ A →
      G.label g ∈ ![P₁, P₂, P₃] l → G.label g ∈ G.species A ∩ ![P₁, P₂, P₃] l :=
    fun hg hgl => mem_inter.2 ⟨mem_image_of_mem _ hg, hgl⟩
  rcases hshape with ⟨ha, hb, hc, hd⟩ | ⟨hlr, hd, hds⟩
  · rcases lt_or_gt_of_ne hjk with hlt | hlt
    · obtain ⟨σ, h0, h1, h2⟩ := lemma2_perm i j k hij hik hjk
      refine ⟨(σ, 0), ?_⟩
      rw [lemma2_cfgOf_zero, ite_eq_left (by rw [h1, h2]; exact hlt), h0, h1, h2, lemma2_mem_cfg]
      exact ⟨_, insert_subset (hsp ha haB) (singleton_subset_iff.2 (hsp hb hbB)), hp2, _,
        hsp hc hj, _, hsp hd hk, (lemma2_insert_eq _ _ _ _).symm⟩
    · obtain ⟨σ, h0, h1, h2⟩ := lemma2_perm i k j hik hij hjk.symm
      refine ⟨(σ, 0), ?_⟩
      rw [lemma2_cfgOf_zero, ite_eq_left (by rw [h1, h2]; exact hlt), h0, h1, h2, lemma2_mem_cfg]
      refine ⟨_, insert_subset (hsp ha haB) (singleton_subset_iff.2 (hsp hb hbB)), hp2, _,
        hsp hd hk, _, hsp hc hj, ?_⟩
      rw [insert_comm]
      exact (lemma2_insert_eq _ _ _ _).symm
  · have hdo : G.label d ∈ G.outerSpecies w ∩ ![P₁, P₂, P₃] k :=
      mem_inter.2 ⟨mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hd, hds⟩), hk⟩
    rcases hlr with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · obtain ⟨σ, h0, h1, h2⟩ := lemma2_perm i j k hij hik hjk
      refine ⟨(σ, 1), ?_⟩
      rw [lemma2_cfgOf_one, h0, h1, h2, lemma2_mem_cfg]
      exact ⟨_, insert_subset (hsp ha haB) (singleton_subset_iff.2 (hsp hb hbB)), hp2, _,
        hsp hc hj, _, hdo, (lemma2_insert_eq _ _ _ _).symm⟩
    · obtain ⟨σ, h0, h1, h2⟩ := lemma2_perm j i k hij.symm hjk hik
      refine ⟨(σ, 2), ?_⟩
      rw [lemma2_cfgOf_two, h0, h1, h2, lemma2_mem_cfg]
      exact ⟨_, insert_subset (hsp ha haB) (singleton_subset_iff.2 (hsp hb hbB)), hp2, _,
        hsp hc hj, _, hdo, (lemma2_insert_eq _ _ _ _).symm⟩

/-- **Step 3 of the proof of Lemma 2, in species.** Every set of species of a case is the set of
species of a quartet `Q →^w P`: genes with these species below `w₁`, below `w₂`, and outside `w`
with a speciation as least common ancestor with `w`. -/
private theorem lemma2_exists_mapsLeft (hG : G.IsTagged) {w : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hw2 : 2 ≤ #w) (hs : G.spec w = true) {P₁ P₂ P₃ : Finset X}
    (hP : IsTripartition P₁ P₂ P₃) {c : Equiv.Perm (Fin 3) × Fin 3} {s : Finset X}
    (hsc : s ∈ lemma2_cfgOf ![G.species (G.left w), G.species (G.right w), G.outerSpecies w]
      ![P₁, P₂, P₃] c) :
    ∃ Q, G.MapsLeft w {P₁, P₂, P₃} Q ∧ G.species Q = s := by
  have hPd := lemma2_parts_disjoint hP
  obtain ⟨σ, t⟩ := c
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hsp : ∀ a b c d : Fin G.m, G.species {a, b, c, d} =
      insert (G.label c) (insert (G.label d) {G.label a, G.label b}) := fun a b c d => by
    rw [lemma2_species_four, lemma2_insert_eq]
  have hB : ∀ l : Fin 3, ![P₁, P₂, P₃] l ∈ ({P₁, P₂, P₃} : Finset (Finset X)) :=
    fun l => lemma2_mem_parts.2 ⟨l, rfl⟩
  rcases (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) t with rfl | rfl | rfl
  · rw [lemma2_cfgOf_zero] at hsc
    split_ifs at hsc with hlt
    · rw [lemma2_mem_cfg] at hsc
      obtain ⟨p, hp, hp2, y, hy, z, hz, rfl⟩ := hsc
      obtain ⟨hcard, hcan⟩ := lemma2_cfg_facts hPd h01 h02 h12 (hp.trans inter_subset_right) hp2
        (mem_inter.1 hy).2 (mem_inter.1 hz).2
      obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.1 hp2
      have hx₁ := hp (mem_insert_self _ _)
      have hx₂ := hp (mem_insert_of_mem (mem_singleton_self _))
      rw [mem_inter] at hx₁ hx₂ hy hz
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx₁.1
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hx₂.1
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hy.1
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hz.1
      refine ⟨{a, b, c, d}, lemma2_mapsLeft_balanced hG hw hw2 hs ha hb hc hd
        ((hsp a b c d).symm ▸ hcard) (hB (σ 0)) hx₁.2 hx₂.2
        ((hsp a b c d).symm ▸ lemma2_canAnchor_iff.2 hcan), hsp a b c d⟩
    · simp at hsc
  · rw [lemma2_cfgOf_one, lemma2_mem_cfg] at hsc
    obtain ⟨p, hp, hp2, y, hy, z, hz, rfl⟩ := hsc
    obtain ⟨hcard, hcan⟩ := lemma2_cfg_facts hPd h01 h02 h12 (hp.trans inter_subset_right) hp2
      (mem_inter.1 hy).2 (mem_inter.1 hz).2
    obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.1 hp2
    have hx₁ := hp (mem_insert_self _ _)
    have hx₂ := hp (mem_insert_of_mem (mem_singleton_self _))
    rw [mem_inter] at hx₁ hx₂ hy hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx₁.1
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx₂.1
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hy.1
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hz.1
    obtain ⟨-, hdw, hds⟩ := mem_filter.1 hd
    refine ⟨{a, b, c, d}, lemma2_mapsLeft_unbalanced hG hw hw2 hs (Or.inl ⟨rfl, rfl⟩) ha hb hc
      hdw hds ((hsp a b c d).symm ▸ hcard) (hB (σ 0)) hx₁.2 hx₂.2
      ((hsp a b c d).symm ▸ lemma2_canAnchor_iff.2 hcan), hsp a b c d⟩
  · rw [lemma2_cfgOf_two, lemma2_mem_cfg] at hsc
    obtain ⟨p, hp, hp2, y, hy, z, hz, rfl⟩ := hsc
    obtain ⟨hcard, hcan⟩ := lemma2_cfg_facts hPd h01.symm h12 h02 (hp.trans inter_subset_right) hp2
      (mem_inter.1 hy).2 (mem_inter.1 hz).2
    obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.1 hp2
    have hx₁ := hp (mem_insert_self _ _)
    have hx₂ := hp (mem_insert_of_mem (mem_singleton_self _))
    rw [mem_inter] at hx₁ hx₂ hy hz
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx₁.1
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx₂.1
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hy.1
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hz.1
    obtain ⟨-, hdw, hds⟩ := mem_filter.1 hd
    refine ⟨{a, b, c, d}, lemma2_mapsLeft_unbalanced hG hw hw2 hs (Or.inr ⟨rfl, rfl⟩) ha hb hc
      hdw hds ((hsp a b c d).symm ▸ hcard) (hB (σ 1)) hx₁.2 hx₂.2
      ((hsp a b c d).symm ▸ lemma2_canAnchor_iff.2 hcan), hsp a b c d⟩

/-- **Steps 2 and 3 of the proof of Lemma 2.** The sets of species of the quartets `Q →^w P` are
the sets of species of the cases. -/
private theorem lemma2_image_eq (hG : G.IsTagged) {w : Finset (Fin G.m)}
    (hw : w ∈ G.clusters) (hw2 : 2 ≤ #w) (hs : G.spec w = true) {P₁ P₂ P₃ : Finset X}
    (hP : IsTripartition P₁ P₂ P₃) :
    (univ.filter (G.MapsLeft w {P₁, P₂, P₃})).image G.species = univ.biUnion
      (lemma2_cfgOf ![G.species (G.left w), G.species (G.right w), G.outerSpecies w]
        ![P₁, P₂, P₃]) := by
  ext s
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_biUnion]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact lemma2_exists_cfgOf hG hw hw2 hP hQ
  · rintro ⟨c, hc⟩
    exact lemma2_exists_mapsLeft hG hw hw2 hs hP hc

/-- **Lemma 2** (`lemma2`, formula (3)). For a speciation node `w` of `G`, with left child `w₁` and
right child `w₂`, and a tripartition `P`, the number of SQ classes with anchor LCA `w` mapped from
left to `P`, counted by their sets of species, is `QI_pro(P, M_w)`.

The proof is the supplement's: the sets of species `α(Q)` of the quartets `Q →^w P` are those of the
balanced cases (two species in `M₁` in one part, two in `M₂` in the two other parts) and of the
unbalanced cases of `(S1)` (two species in `M_x` in one part, one in `M_{3-x}` and one in `M₃` in the
two other parts); distinct cases give distinct sets of species, since the sets of `M_w` are
pairwise disjoint and so are the parts of `P`; so their number is the sum `(S2)`, which is formula
(3). The supplement leaves three of these steps unstated (E7 in the report): that `M₁`, `M₂` and `M₃`
are pairwise disjoint (Step 1), that every case is the set of species of a quartet `Q →^w P`
(Step 3), and that distinct cases give distinct sets of species (Step 4). -/
theorem lemma2 (hG : G.IsTagged) {w : Finset (Fin G.m)} (hw : w ∈ G.internal)
    (hs : G.spec w = true) {P₁ P₂ P₃ : Finset X} (hP : IsTripartition P₁ P₂ P₃) :
    (#((univ.filter (G.MapsLeft w {P₁, P₂, P₃})).image G.species) : ℝ) =
      G.qiProNode P₁ P₂ P₃ w := by
  obtain ⟨hwc, hw2⟩ := mem_filter.1 hw
  rw [lemma2_image_eq hG hwc hw2 hs hP, card_biUnion fun c _ c' _ h =>
    lemma2_disjoint_cfgOf (lemma2_sets_disjoint hG hwc hw2 hs) (lemma2_parts_disjoint hP) h]
  push_cast
  exact lemma2_sum_card (lemma2_parts_disjoint hP)

end GeneTree

end AstralPro
