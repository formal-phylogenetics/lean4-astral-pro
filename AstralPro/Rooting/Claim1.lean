module

public import AstralPro.Score.Defs
public import Phylogenetics.Hierarchy.Counts

/-!
# Claim 1: the per-locus score needs only a partially correct root

Zhang et al. 2020, "Per-Locus Quartet Score", Claim 1: "If all nodes on the path between the root `r`
and a node `u` are tagged as speciations, changing the root to any branch on the path does not alter
the PL quartet score." The supplement's sketch states it for a branch whose upper end and every node
above it are speciations (`claim1_general`).

## Rerooting

Rerooting `G` on the branch above its cluster `C` gives the rooted tree whose root has the children
`C` and its complement, and whose other clusters are the sides of the splits of `G` contained in one
of them (`rerootClusters`). Each node of the unrooted tree keeps its tag: a node is identified by its
partition of the genes into the sides of its edges (`nodePartition`). The old root, of degree two,
disappears, and the new root is tagged as a speciation.

## Proof

The rerooted tree has the same unrooted tree (`root_isBinaryHierarchy_reroot`), hence the same
topologies on the quartets (`root_matches_reroot_iff`). The clusters of `G` contained in `C` or
disjoint from it keep their children and their tags. The other clusters of the rerooted tree, its
root and the nodes of the path from the old root, have children with disjoint species, since every
node strictly above `C` is a speciation (`root_new_disjoint`); so the rerooted tree is a tagged tree
(`root_isTagged_reroot`). The leaves fall into regions, `C` and the subtrees hanging off the path,
with pairwise disjoint species. The least common ancestor of a set of genes changes only when the
set meets two regions, and then it is a speciation in both rootings, so the SQs are the same
(`root_sqs_reroot`). The anchor LCA of a quartet is the least common ancestor of three of its genes,
the smallest such (`root_anchorLCA_spec`), and two SQs on the same species meet the regions alike;
so their anchor LCAs coincide in one rooting exactly when they coincide in the other
(`root_anchorLCA_reroot_iff`), and the classes that the score counts are the same
(`root_plScore_reroot`). The supplement's sketch states that the classes stay the same and gives no
argument (E11 in the report).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The partition of the leaves at the node `U` of a rooted tree `H`: its children, and the rest of
the leaves unless `U` is the root. -/
def nodePartition {L : Type*} [Fintype L] [DecidableEq L] (H : Finset (Finset L)) (U : Finset L) :
    Finset (Finset L) :=
  if U = univ then childClusters H U else insert Uᶜ (childClusters H U)

/-- The clusters of the rooted tree `H` rerooted on the branch above its cluster `C`. -/
def rerootClusters {L : Type*} [Fintype L] [DecidableEq L] (H : Finset (Finset L)) (C : Finset L) :
    Finset (Finset L) :=
  insert univ ((unroot H).filter fun D => D ⊆ C ∨ D ⊆ Cᶜ)

/-! ### The clusters of a rerooted tree

Rerooting the binary tree `H` on the branch above its cluster `C` keeps the unrooted tree. The
clusters of `H` contained in `C` or disjoint from it, the subtrees hanging off the path from the old
root to `C`, are clusters of the new tree with the same children. The other clusters of the new
tree are its root, with the children `C` and `Cᶜ`, and the complements `Dᶜ` of the clusters `D` of
`H` above `C`: with `P` the parent of `D`, the node `P` of the unrooted tree becomes the cluster
`Dᶜ`, with the children `P \ D` and `Pᶜ`. -/

section Reroot

variable {L : Type*} [Fintype L] [DecidableEq L] {H : Finset (Finset L)} {C : Finset L}

theorem root_mem_rerootClusters {D : Finset L} :
    D ∈ rerootClusters H C ↔ D = univ ∨ (D ∈ unroot H ∧ (D ⊆ C ∨ D ⊆ Cᶜ)) := by
  rw [rerootClusters, mem_insert, mem_filter]

theorem root_compl_nonempty {A : Finset L} (hA : A ≠ univ) : Aᶜ.Nonempty :=
  (compl_ne_univ_iff_nonempty Aᶜ).1 (by rwa [compl_compl])

/-- In a binary hierarchy, the children of a cluster `U` with two leaves or more are any one of
them, `A`, and `U \ A`. -/
theorem root_childClusters_eq_pair (hH : IsBinaryHierarchy H) {U A : Finset L} (hU : U ∈ H)
    (h2 : 2 ≤ #U) (hA : A ∈ childClusters H U) : childClusters H U = {A, U \ A} := by
  obtain ⟨B₁, B₂, hne, heq⟩ :=
    card_eq_two.1 ((isBinaryHierarchy_iff_card_childClusters.1 hH).2 U hU h2)
  have hsup := hH.1.sup_childClusters h2
  have hB₁ : B₁ ∈ childClusters H U := heq ▸ mem_insert_self _ _
  have hB₂ : B₂ ∈ childClusters H U := heq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hdisj := hH.1.disjoint_of_mem_childClusters hB₁ hB₂ hne
  rw [heq, sup_insert, sup_singleton] at hsup
  change B₁ ∪ B₂ = U at hsup
  rw [heq] at hA ⊢
  rcases mem_insert.1 hA with rfl | h
  · rw [← hsup, union_sdiff_cancel_left hdisj]
  · rw [mem_singleton] at h
    subst h
    rw [← hsup, union_sdiff_cancel_right hdisj, pair_comm]

theorem root_sdiff_mem_childClusters (hH : IsBinaryHierarchy H) {U A : Finset L} (hU : U ∈ H)
    (h2 : 2 ≤ #U) (hA : A ∈ childClusters H U) : U \ A ∈ childClusters H U := by
  rw [root_childClusters_eq_pair hH hU h2 hA]
  exact mem_insert_of_mem (mem_singleton_self _)

theorem root_ne_sdiff (hH : IsHierarchy H) {U A : Finset L} (hA : A ∈ childClusters H U) :
    A ≠ U \ A := by
  intro h
  obtain ⟨a, ha⟩ := hH.2.2.1 A (mem_childClusters.1 hA).1
  have : a ∈ U \ A := by rw [← h]; exact ha
  exact (mem_sdiff.1 this).2 ha

/-- A symmetric relation that holds between the two children of a node of a binary tree holds
between any two distinct children. -/
theorem root_of_mem_childClusters (hH : IsBinaryHierarchy H) {U A₀ A B : Finset L}
    (hU : U ∈ H) (h2 : 2 ≤ #U) (hA₀ : A₀ ∈ childClusters H U) (hA : A ∈ childClusters H U)
    (hB : B ∈ childClusters H U) (hAB : A ≠ B) {p : Finset L → Finset L → Prop}
    (hp : ∀ A B, p A B → p B A) (h : p A₀ (U \ A₀)) : p A B := by
  rw [root_childClusters_eq_pair hH hU h2 hA₀, mem_insert, mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact absurd rfl hAB
  · exact h
  · exact hp _ _ h
  · exact absurd rfl hAB

omit [DecidableEq L] in
theorem root_two_le_card (hH : IsHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ) :
    2 ≤ Fintype.card L := by
  have h1 := (hH.2.2.1 C hC).card_pos
  have h2 := card_lt_card (ssubset_univ_iff.2 hCu)
  rw [card_univ] at h2
  omega

/-- The rerooted tree is a binary rooted tree with the same unrooted tree. -/
theorem root_isBinaryHierarchy_reroot (hH : IsBinaryHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ) :
    IsBinaryHierarchy (rerootClusters H C) ∧ unroot (rerootClusters H C) = unroot H :=
  counts_reroot_spec hH (root_two_le_card hH.1 hC hCu) (mem_unroot.2 (Or.inl ⟨hC, hCu⟩))

/-- A cluster of `H` is contained in `C` or disjoint from it exactly when it does not strictly
contain `C`. -/
theorem root_kept_iff (hH : IsHierarchy H) (hC : C ∈ H) {V : Finset L} (hV : V ∈ H) :
    (V ⊆ C ∨ V ⊆ Cᶜ) ↔ ¬ C ⊂ V := by
  obtain ⟨c, hc⟩ := hH.2.2.1 C hC
  constructor
  · rintro (h | h) hCV
    · exact not_subset_of_ssubset hCV h
    · exact mem_compl.1 (h (hCV.subset hc)) hc
  · intro h
    rcases hH.2.2.2 V hV C hC with h' | h' | h'
    · exact Or.inl h'
    · left
      by_contra hVC
      exact h (ssubset_of_subset_not_subset h' hVC)
    · exact Or.inr (subset_compl_iff_disjoint_right.2 h')

theorem root_ne_univ_of_kept (hH : IsHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ) {V : Finset L}
    (hV : V ⊆ C ∨ V ⊆ Cᶜ) : V ≠ univ := by
  rintro rfl
  rcases hV with h | h
  · exact hCu (univ_subset_iff.1 h)
  · obtain ⟨c, hc⟩ := hH.2.2.1 C hC
    exact mem_compl.1 (h (mem_univ c)) hc

theorem root_mem_reroot_of_kept (hH : IsHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ)
    {V : Finset L} (hV : V ∈ H) (hk : V ⊆ C ∨ V ⊆ Cᶜ) : V ∈ rerootClusters H C :=
  root_mem_rerootClusters.2
    (Or.inr ⟨mem_unroot.2 (Or.inl ⟨hV, root_ne_univ_of_kept hH hC hCu hk⟩), hk⟩)

theorem root_compl_mem_reroot (hC : C ∈ H) (hCu : C ≠ univ) : Cᶜ ∈ rerootClusters H C :=
  root_mem_rerootClusters.2
    (Or.inr ⟨compl_mem_unroot.2 (mem_unroot.2 (Or.inl ⟨hC, hCu⟩)), Or.inr Subset.rfl⟩)

/-- A cluster of the rerooted tree inside a cluster `U ≠ univ` of `H` is a cluster of `H`. -/
theorem root_mem_of_mem_reroot_of_subset (hH : IsHierarchy H) {U W : Finset L} (hU : U ∈ H)
    (hUu : U ≠ univ) (hW : W ∈ rerootClusters H C) (hWU : W ⊆ U) : W ∈ H := by
  rcases root_mem_rerootClusters.1 hW with rfl | ⟨hW, -⟩
  · exact absurd (univ_subset_iff.1 hWU) hUu
  · exact counts_mem_of_mem_unroot_of_subset hH hU hUu hW hWU

theorem root_childClusters_congr {H H' : Finset (Finset L)} {U : Finset L}
    (h : ∀ W, W ⊂ U → (W ∈ H ↔ W ∈ H')) : childClusters H U = childClusters H' U := by
  ext B
  simp only [mem_childClusters]
  constructor
  · rintro ⟨hB, hBU, hmax⟩
    exact ⟨(h B hBU).1 hB, hBU, fun D hD hBD hDU => hmax D ((h D hDU).2 hD) hBD hDU⟩
  · rintro ⟨hB, hBU, hmax⟩
    exact ⟨(h B hBU).2 hB, hBU, fun D hD hBD hDU => hmax D ((h D hDU).1 hD) hBD hDU⟩

/-- A cluster of `H` off the path above `C` has the same children in the rerooted tree. -/
theorem root_childClusters_reroot_of_kept (hH : IsHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ)
    {U : Finset L} (hU : U ∈ H) (hk : U ⊆ C ∨ U ⊆ Cᶜ) :
    childClusters (rerootClusters H C) U = childClusters H U := by
  have hUu := root_ne_univ_of_kept hH hC hCu hk
  refine root_childClusters_congr fun W hWU => ⟨fun hW =>
    root_mem_of_mem_reroot_of_subset hH hU hUu hW hWU.subset, fun hW =>
    root_mem_reroot_of_kept hH hC hCu hW ?_⟩
  rcases hk with h | h
  · exact Or.inl (hWU.subset.trans h)
  · exact Or.inr (hWU.subset.trans h)

/-- A set of leaves whose least common ancestor in `H` is off the path above `C` has the same
least common ancestor in the rerooted tree. -/
theorem root_lca_reroot_of_kept (hH : IsBinaryHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ)
    {T : Finset L} (hT : T.Nonempty) (hk : lca H T ⊆ C ∨ lca H T ⊆ Cᶜ) :
    lca (rerootClusters H C) T = lca H T := by
  have hR := (root_isBinaryHierarchy_reroot hH hC hCu).1
  have hz := hH.1.lca_mem hT
  have hzR := root_mem_reroot_of_kept hH.1 hC hCu hz hk
  have h1 : lca (rerootClusters H C) T ⊆ lca H T := lca_subset hzR (subset_lca _ _)
  have h2 : lca (rerootClusters H C) T ∈ H := root_mem_of_mem_reroot_of_subset hH.1 hz
    (root_ne_univ_of_kept hH.1 hC hCu hk) (hR.1.lca_mem hT) h1
  exact Subset.antisymm h1 (lca_subset h2 (subset_lca _ _))

/-- The clusters of the rerooted tree that are not clusters of `H` off the path above `C`: the
root, and the complements `Dᶜ` of the clusters `D ⊇ C` of `H` whose parent `P` is not the root,
with the children `P \ D` and `Pᶜ`. -/
theorem root_new_cases (hH : IsBinaryHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ) {U : Finset L}
    (hU : U ∈ rerootClusters H C) (hnew : ¬ (U ∈ H ∧ (U ⊆ C ∨ U ⊆ Cᶜ))) :
    U = univ ∨ ∃ D ∈ H, C ⊆ D ∧ U = Dᶜ ∧ D ≠ univ ∧ parentCluster H D ≠ univ ∧
      childClusters (rerootClusters H C) U =
        {parentCluster H D \ D, (parentCluster H D)ᶜ} := by
  rcases root_mem_rerootClusters.1 hU with rfl | ⟨hUT, hk⟩
  · exact Or.inl rfl
  right
  have hUH : U ∉ H := fun h => hnew ⟨h, hk⟩
  obtain ⟨hD, hDu⟩ : Uᶜ ∈ H ∧ Uᶜ ≠ univ :=
    (mem_unroot.1 hUT).resolve_left fun h => hUH h.1
  have hR := (root_isBinaryHierarchy_reroot hH hC hCu).1
  have hCD : C ⊆ Uᶜ := by
    rcases hk with h | h
    · exfalso
      have hCcD : Cᶜ ⊆ Uᶜ := compl_subset_compl.2 h
      rcases hH.1.2.2.2 _ hD C hC with h' | h' | h'
      · obtain ⟨x, hx⟩ := root_compl_nonempty hCu
        exact mem_compl.1 hx (h' (hCcD hx))
      · refine hDu (eq_univ_iff_forall.2 fun x => ?_)
        by_cases hx : x ∈ C
        · exact h' hx
        · exact hCcD (mem_compl.2 hx)
      · apply hUH
        have : Uᶜ = Cᶜ := Subset.antisymm (subset_compl_iff_disjoint_right.2 h') hCcD
        rw [← compl_compl U, this, compl_compl]
        exact hC
    · exact subset_compl_comm.1 h
  refine ⟨Uᶜ, hD, hCD, (compl_compl U).symm, hDu, ?_⟩
  set D := Uᶜ with hDdef
  have hUD : U = Dᶜ := by rw [hDdef, compl_compl]
  have hP := hH.1.parentCluster_mem hD hDu
  have hDP := hH.1.ssubset_parentCluster hD hDu
  have hDch := hH.1.mem_childClusters_parentCluster hD hDu
  have hP2 : 2 ≤ #(parentCluster H D) := by
    have := card_lt_card hDP
    have := (hH.1.2.2.1 D hD).card_pos
    omega
  have hsd := root_sdiff_mem_childClusters hH hP hP2 hDch
  have hPu : parentCluster H D ≠ univ := by
    intro hPu
    apply hUH
    have : U = parentCluster H D \ D := by rw [hPu, hUD, compl_eq_univ_sdiff]
    rw [this]
    exact (mem_childClusters.1 hsd).1
  refine ⟨hPu, ?_⟩
  have hsdH := (mem_childClusters.1 hsd).1
  have hsdC : parentCluster H D \ D ⊆ Cᶜ := fun x hx =>
    mem_compl.2 fun hxC => (mem_sdiff.1 hx).2 (hCD hxC)
  have hPcC : (parentCluster H D)ᶜ ⊆ Cᶜ := compl_subset_compl.2 (hCD.trans hDP.subset)
  refine hR.1.childClusters_eq_pair (root_mem_reroot_of_kept hH.1 hC hCu hsdH (Or.inr hsdC))
    (root_mem_rerootClusters.2 (Or.inr ⟨compl_mem_unroot.2 (mem_unroot.2 (Or.inl ⟨hP, hPu⟩)),
      Or.inr hPcC⟩))
    (disjoint_left.2 fun x hx hx' => mem_compl.1 hx' (mem_sdiff.1 hx).1) ?_
  rw [hUD]
  ext x
  simp only [mem_union, mem_sdiff, mem_compl]
  constructor
  · rintro (⟨-, hx⟩ | hx)
    · exact hx
    · exact fun hxD => hx (hDP.subset hxD)
  · intro hx
    by_cases hxP : x ∈ parentCluster H D
    · exact Or.inl ⟨hxP, hx⟩
    · exact Or.inr hxP

/-- If the least common ancestor of `T` in `H` is strictly above `C`, its least common ancestor in
the rerooted tree is not a cluster of `H` off the path above `C`. -/
theorem root_new_lca (hH : IsBinaryHierarchy H) (hC : C ∈ H) {T : Finset L}
    (h : C ⊂ lca H T) :
    ¬ (lca (rerootClusters H C) T ∈ H ∧
      (lca (rerootClusters H C) T ⊆ C ∨ lca (rerootClusters H C) T ⊆ Cᶜ)) := by
  rintro ⟨hm, hk⟩
  have h1 : lca H T ⊆ lca (rerootClusters H C) T := lca_subset hm (subset_lca _ _)
  exact (root_kept_iff hH.1 hC hm).1 hk (Finset.ssubset_of_ssubset_of_subset h h1)

/-- A cluster other than the root is determined by the partition of the leaves at its node. -/
theorem root_eq_of_nodePartition_eq (hH : IsHierarchy H) {U V : Finset L} (hU : U ∈ H)
    (hV : V ∈ H) (hUu : U ≠ univ) (hVu : V ≠ univ)
    (h : nodePartition H V = nodePartition H U) : V = U := by
  have hmem : Uᶜ ∈ nodePartition H V := by
    rw [h, nodePartition, ite_eq_right hUu]
    exact mem_insert_self _ _
  rw [nodePartition, ite_eq_right hVu, mem_insert] at hmem
  rcases hmem with h' | h'
  · exact (compl_inj_iff.1 h').symm
  · exfalso
    obtain ⟨-, hUcV, -⟩ := mem_childClusters.1 h'
    obtain ⟨v, hvV, hvU⟩ := exists_of_ssubset hUcV
    rw [notMem_compl] at hvU
    rcases hH.subset_or_subset_of_mem hV hU hvV hvU with h'' | h''
    · obtain ⟨x, hx⟩ := root_compl_nonempty hUu
      exact mem_compl.1 hx (h'' (hUcV.subset hx))
    · refine hVu (eq_univ_iff_forall.2 fun x => ?_)
      by_cases hx : x ∈ U
      · exact h'' hx
      · exact hUcV.subset (mem_compl.2 hx)

theorem root_nodePartition_reroot_of_kept (hH : IsHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ)
    {U : Finset L} (hU : U ∈ H) (hk : U ⊆ C ∨ U ⊆ Cᶜ) :
    nodePartition (rerootClusters H C) U = nodePartition H U := by
  have hUu := root_ne_univ_of_kept hH hC hCu hk
  rw [nodePartition, nodePartition, ite_eq_right hUu, ite_eq_right hUu,
    root_childClusters_reroot_of_kept hH hC hCu hU hk]

/-! ### Species along the path above `C`

When every node strictly above `C` has children with disjoint species, the leaves fall into regions
(`C` and the subtrees hanging off the path above it) with pairwise disjoint species. -/

variable {Y : Type*} [DecidableEq Y] {α : L → Y}

theorem root_ssubset_lca_pair (hH : IsHierarchy H) {D : Finset L} (hD : D ∈ H) {x y : L}
    (hx : x ∈ D) (hy : y ∉ D) : D ⊂ lca H {x, y} := by
  have hV := hH.lca_mem (insert_nonempty x {y})
  have hxV : x ∈ lca H {x, y} := subset_lca H _ (mem_insert_self _ _)
  have hyV : y ∈ lca H {x, y} := subset_lca H _ (mem_insert_of_mem (mem_singleton_self _))
  rcases hH.subset_or_subset_of_mem hV hD hxV hx with h | h
  · exact absurd (h hyV) hy
  · exact ssubset_of_subset_not_subset h fun h' => hy (h' hyV)

/-- Two leaves whose least common ancestor is strictly above `C` are in different species. -/
theorem root_label_ne (hH : IsHierarchy H) (hC : C ∈ H)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {x y : L} (h : C ⊂ lca H {x, y}) : α x ≠ α y := by
  have hV := hH.lca_mem (insert_nonempty x {y})
  have hxV : x ∈ lca H {x, y} := subset_lca H _ (mem_insert_self _ _)
  have hyV : y ∈ lca H {x, y} := subset_lca H _ (mem_insert_of_mem (mem_singleton_self _))
  have h2 : 2 ≤ #(lca H {x, y}) := by
    have := card_lt_card h
    have := (hH.2.2.1 C hC).card_pos
    omega
  obtain ⟨A, hA, hxA⟩ := hH.exists_mem_childClusters h2 hxV
  obtain ⟨B, hB, hyB⟩ := hH.exists_mem_childClusters h2 hyV
  have hAB : A ≠ B := by
    rintro rfl
    exact not_subset_of_ssubset (mem_childClusters.1 hA).2.1
      (lca_subset (mem_childClusters.1 hA).1 (insert_subset hxA (singleton_subset_iff.2 hyB)))
  intro hxy
  exact disjoint_left.1 (hsp _ hV h2 h A hA B hB hAB) (mem_image_of_mem α hxA)
    (hxy ▸ mem_image_of_mem α hyB)

/-- A cluster of `H` containing `C` and its complement have disjoint species. -/
theorem root_disjoint_image_compl (hH : IsHierarchy H) (hC : C ∈ H)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {D : Finset L} (hD : D ∈ H) (hCD : C ⊆ D) : Disjoint (D.image α) (Dᶜ.image α) := by
  rw [disjoint_left]
  intro s hs hs'
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
  obtain ⟨y, hy, hxy⟩ := mem_image.1 hs'
  exact root_label_ne hH hC hsp
    (Finset.ssubset_of_subset_of_ssubset hCD (root_ssubset_lca_pair hH hD hx (mem_compl.1 hy)))
    hxy.symm

/-- Two leaves of the same species are on the same side of every cluster containing `C`. -/
theorem root_mem_iff_of_label_eq (hH : IsHierarchy H) (hC : C ∈ H)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {D : Finset L} (hD : D ∈ H) (hCD : C ⊆ D) {x y : L} (hxy : α x = α y) : x ∈ D ↔ y ∈ D := by
  have key : ∀ {x y : L}, α x = α y → x ∈ D → y ∈ D := fun {x y} hxy hx => by
    by_contra hy
    exact disjoint_left.1 (root_disjoint_image_compl hH hC hsp hD hCD) (mem_image_of_mem α hx)
      (hxy ▸ mem_image_of_mem α (mem_compl.2 hy))
  exact ⟨key hxy, key hxy.symm⟩

/-- The least common ancestor of `T` is strictly above `C` exactly when some cluster containing
`C` separates two leaves of `T`. -/
theorem root_ssubset_lca_iff (hH : IsBinaryHierarchy H) (hC : C ∈ H) {T : Finset L}
    (hT : T.Nonempty) : C ⊂ lca H T ↔ ∃ D ∈ H, C ⊆ D ∧ (T ∩ D).Nonempty ∧ ¬ T ⊆ D := by
  have hV := hH.1.lca_mem hT
  constructor
  · intro h
    obtain ⟨A, hA, hCA⟩ := hH.1.exists_mem_childClusters_superset hC h
    have h2 : 2 ≤ #(lca H T) := by
      have := card_lt_card h
      have := (hH.1.2.2.1 C hC).card_pos
      omega
    refine ⟨A, (mem_childClusters.1 hA).1, hCA, ?_, fun hTA =>
      not_subset_of_ssubset (mem_childClusters.1 hA).2.1 (lca_subset (mem_childClusters.1 hA).1 hTA)⟩
    by_contra hne
    have hsd := root_sdiff_mem_childClusters hH hV h2 hA
    have hTsd : T ⊆ lca H T \ A := fun t ht =>
      mem_sdiff.2 ⟨subset_lca H T ht, fun htA => hne ⟨t, mem_inter.2 ⟨ht, htA⟩⟩⟩
    exact not_subset_of_ssubset (mem_childClusters.1 hsd).2.1
      (lca_subset (mem_childClusters.1 hsd).1 hTsd)
  · rintro ⟨D, hD, hCD, ⟨t, ht⟩, hTD⟩
    rw [mem_inter] at ht
    rcases hH.1.subset_or_subset_of_mem hV hD (subset_lca H T ht.1) ht.2 with h | h
    · exact absurd ((subset_lca H T).trans h) hTD
    · exact Finset.ssubset_of_subset_of_ssubset hCD
        (ssubset_of_subset_not_subset h fun h' => hTD ((subset_lca H T).trans h'))

/-- If the least common ancestor of `T₁` is strictly above `C`, so is the least common ancestor of
any set `T₂` with the same species. -/
theorem root_ssubset_lca_of_image_eq (hH : IsBinaryHierarchy H) (hC : C ∈ H)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {T₁ T₂ : Finset L} (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (himg : T₁.image α = T₂.image α)
    (h : C ⊂ lca H T₁) : C ⊂ lca H T₂ := by
  obtain ⟨D, hD, hCD, ⟨t, ht⟩, hTD⟩ := (root_ssubset_lca_iff hH hC hT₁).1 h
  have partner : ∀ x ∈ T₁, ∃ y ∈ T₂, α x = α y := fun x hx => by
    have : α x ∈ T₂.image α := by rw [← himg]; exact mem_image_of_mem α hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    exact ⟨y, hy, hyx.symm⟩
  refine (root_ssubset_lca_iff hH hC hT₂).2 ⟨D, hD, hCD, ?_, fun hT₂D => hTD fun x hx => ?_⟩
  · rw [mem_inter] at ht
    obtain ⟨y, hy, hxy⟩ := partner t ht.1
    exact ⟨y, mem_inter.2 ⟨hy, (root_mem_iff_of_label_eq hH.1 hC hsp hD hCD hxy).1 ht.2⟩⟩
  · obtain ⟨y, hy, hxy⟩ := partner x hx
    exact (root_mem_iff_of_label_eq hH.1 hC hsp hD hCD hxy).2 (hT₂D hy)

/-- Sets of leaves with the same species whose least common ancestor is above `C` have the same
least common ancestor. -/
theorem root_lca_eq_of_image_eq (hH : IsBinaryHierarchy H) (hC : C ∈ H)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {T₁ T₂ : Finset L} (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (himg : T₁.image α = T₂.image α)
    (h : C ⊂ lca H T₁) : lca H T₁ = lca H T₂ := by
  have key : ∀ T T' : Finset L, T.Nonempty → T.image α = T'.image α → C ⊂ lca H T →
      lca H T' ⊆ lca H T := by
    intro T T' hT himg' hCT
    refine lca_subset (hH.1.lca_mem hT) fun y hy => ?_
    have : α y ∈ T.image α := by rw [himg']; exact mem_image_of_mem α hy
    obtain ⟨x, hx, hxy⟩ := mem_image.1 this
    exact (root_mem_iff_of_label_eq hH.1 hC hsp (hH.1.lca_mem hT) hCT.subset hxy).1
      (subset_lca H T hx)
  exact Subset.antisymm (key T₂ T₁ hT₂ himg.symm
    (root_ssubset_lca_of_image_eq hH hC hsp hT₁ hT₂ himg h)) (key T₁ T₂ hT₁ himg h)

/-- A cluster of the rerooted tree that is not a cluster of `H` off the path above `C` contains,
with a leaf, every leaf of the same species. -/
theorem root_mem_new_of_label_eq (hH : IsBinaryHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {U : Finset L} (hU : U ∈ rerootClusters H C) (hnew : ¬ (U ∈ H ∧ (U ⊆ C ∨ U ⊆ Cᶜ)))
    {x y : L} (hxy : α x = α y) (hx : x ∈ U) : y ∈ U := by
  rcases root_new_cases hH hC hCu hU hnew with rfl | ⟨D, hD, hCD, rfl, -⟩
  · exact mem_univ y
  · rw [mem_compl] at hx ⊢
    rwa [← root_mem_iff_of_label_eq hH.1 hC hsp hD hCD hxy]

/-- Sets of leaves with the same species whose least common ancestor in `H` is above `C` have the
same least common ancestor in the rerooted tree. -/
theorem root_lca_reroot_eq_of_image_eq (hH : IsBinaryHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {T₁ T₂ : Finset L} (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) (himg : T₁.image α = T₂.image α)
    (h : C ⊂ lca H T₁) : lca (rerootClusters H C) T₁ = lca (rerootClusters H C) T₂ := by
  have hR := (root_isBinaryHierarchy_reroot hH hC hCu).1
  have key : ∀ T T' : Finset L, T.Nonempty → T.image α = T'.image α → C ⊂ lca H T →
      lca (rerootClusters H C) T' ⊆ lca (rerootClusters H C) T := by
    intro T T' hT himg' hCT
    refine lca_subset (hR.1.lca_mem hT) fun y hy => ?_
    have : α y ∈ T.image α := by rw [himg']; exact mem_image_of_mem α hy
    obtain ⟨x, hx, hxy⟩ := mem_image.1 this
    exact root_mem_new_of_label_eq hH hC hCu hsp (hR.1.lca_mem hT) (root_new_lca hH hC hCT) hxy
      (subset_lca _ T hx)
  exact Subset.antisymm (key T₂ T₁ hT₂ himg.symm
    (root_ssubset_lca_of_image_eq hH hC hsp hT₁ hT₂ himg h)) (key T₁ T₂ hT₁ himg h)

/-- The new nodes of the rerooted tree, its root and the nodes on the path from the old root, have
children with disjoint species. -/
theorem root_new_disjoint (hH : IsBinaryHierarchy H) (hC : C ∈ H) (hCu : C ≠ univ)
    (hsp : ∀ V ∈ H, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters H V, ∀ B ∈ childClusters H V,
      A ≠ B → Disjoint (A.image α) (B.image α))
    {U : Finset L} (hU : U ∈ rerootClusters H C) (hnew : ¬ (U ∈ H ∧ (U ⊆ C ∨ U ⊆ Cᶜ)))
    {A B : Finset L} (hA : A ∈ childClusters (rerootClusters H C) U)
    (hB : B ∈ childClusters (rerootClusters H C) U) (hAB : A ≠ B) :
    Disjoint (A.image α) (B.image α) := by
  have hR := (root_isBinaryHierarchy_reroot hH hC hCu).1
  have key : ∀ E F : Finset L, childClusters (rerootClusters H C) U = {E, F} →
      Disjoint (E.image α) (F.image α) → Disjoint (A.image α) (B.image α) := by
    intro E F hEF hd
    rw [hEF, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact hd
    · exact hd.symm
    · exact absurd rfl hAB
  rcases root_new_cases hH hC hCu hU hnew with rfl | ⟨D, hD, hCD, rfl, hDu, -, hch⟩
  · exact key C Cᶜ (hR.1.childClusters_eq_pair
      (root_mem_reroot_of_kept hH.1 hC hCu hC (Or.inl Subset.rfl)) (root_compl_mem_reroot hC hCu)
      disjoint_compl_right (union_compl C)) (root_disjoint_image_compl hH.1 hC hsp hC Subset.rfl)
  · have hP := hH.1.parentCluster_mem hD hDu
    have hDP := hH.1.ssubset_parentCluster hD hDu
    exact key _ _ hch ((root_disjoint_image_compl hH.1 hC hsp hP (hCD.trans hDP.subset)).mono_left
      (image_subset_image sdiff_subset))

end Reroot

namespace GeneTree

/-- `G` rerooted on the branch above its cluster `C`. Each node keeps its tag, the new root is a
speciation with left child `C`, and each other node has one of its children as its left child. -/
def reroot (G : GeneTree X) (C : Finset (Fin G.m)) : GeneTree X where
  m := G.m
  clusters := rerootClusters G.clusters C
  label := G.label
  left U := if U = univ then C else
    if h : (childClusters (rerootClusters G.clusters C) U).Nonempty then h.choose else ∅
  spec U := if U = univ then true else
    decide (∃ V ∈ G.internal, V ≠ univ ∧
      nodePartition G.clusters V = nodePartition (rerootClusters G.clusters C) U ∧ G.spec V = true)

variable {G : GeneTree X}

/-! ### The anchor LCA as the least common ancestor of three genes of the quartet -/

omit [Fintype X] [DecidableEq X] in
/-- An anchor `U` of `Q` is the least common ancestor of the genes of `Q` below it, which are two or
more. -/
theorem root_lca_inter_eq_of_anchor (hG : IsBinaryHierarchy G.clusters) {Q U : Finset (Fin G.m)}
    (hU : U ∈ G.anchors Q) : lca G.clusters (U ∩ Q) = U ∧ 2 ≤ #(U ∩ Q) ∧ ¬ Q ⊆ U := by
  obtain ⟨hUH, -, h2, hch, hQU⟩ := mem_filter.1 hU
  obtain ⟨A, hA⟩ := card_pos.1 (lt_of_lt_of_le two_pos (hG.1.two_le_card_childClusters h2))
  have hB := root_sdiff_mem_childClusters hG hUH h2 hA
  obtain ⟨a, ha⟩ := hch A hA
  obtain ⟨b, hb⟩ := hch _ hB
  rw [mem_inter] at ha hb
  have haU := (mem_childClusters.1 hA).2.1.subset ha.1
  have hbU := (mem_childClusters.1 hB).2.1.subset hb.1
  have hab : a ≠ b := fun h => (mem_sdiff.1 hb.1).2 (h ▸ ha.1)
  have hlca := hG.1.lca_pair_eq_of_mem_childClusters hUH hA hB (root_ne_sdiff hG.1 hA) ha.1 hb.1
  have hsub : ({a, b} : Finset (Fin G.m)) ⊆ U ∩ Q :=
    insert_subset (mem_inter.2 ⟨haU, ha.2⟩) (singleton_subset_iff.2 (mem_inter.2 ⟨hbU, hb.2⟩))
  refine ⟨Subset.antisymm (lca_subset hUH inter_subset_left) ?_, ?_, hQU⟩
  · calc U = lca G.clusters {a, b} := hlca.symm
      _ ⊆ lca G.clusters (U ∩ Q) := lca_mono _ hsub
  · exact (card_pair hab).symm.le.trans (card_le_card hsub)

omit [Fintype X] [DecidableEq X] in
/-- The least common ancestor of genes `S` of `Q`, two or more but not all, that are all the genes of
`Q` below it, is an anchor of `Q`. -/
theorem root_lca_mem_anchors (hG : IsBinaryHierarchy G.clusters) {Q S : Finset (Fin G.m)}
    (hSQ : S ⊆ Q) (h2 : 2 ≤ #S) (hne : S ≠ Q) (hS : lca G.clusters S ∩ Q = S) :
    lca G.clusters S ∈ G.anchors Q := by
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hZ := hG.1.lca_mem hSne
  have hZ2 : 2 ≤ #(lca G.clusters S) := h2.trans (card_le_card (subset_lca _ _))
  refine mem_filter.2 ⟨hZ, hZ, hZ2, fun B hB => ?_, fun hQZ => hne ?_⟩
  · by_contra hBQ
    have hsd := root_sdiff_mem_childClusters hG hZ hZ2 hB
    have hSsub : S ⊆ lca G.clusters S \ B := fun s hs =>
      mem_sdiff.2 ⟨subset_lca _ _ hs, fun hsB => hBQ ⟨s, mem_inter.2 ⟨hsB, hSQ hs⟩⟩⟩
    exact not_subset_of_ssubset (mem_childClusters.1 hsd).2.1
      (lca_subset (mem_childClusters.1 hsd).1 hSsub)
  · rw [← hS, inter_eq_right.2 hQZ]

omit [Fintype X] [DecidableEq X] in
/-- For a quartet `Q` of a binary tree, the anchor LCA is the least common ancestor of three genes of
`Q`, the smallest among the least common ancestors of three genes of `Q`: of the genes below the
upper anchor when `Q` is unbalanced, of all of `Q` when it is balanced. -/
theorem root_anchorLCA_spec (hG : IsBinaryHierarchy G.clusters) {Q : Finset (Fin G.m)}
    (hQ : #Q = 4) : ∃ T₀ ⊆ Q, #T₀ = 3 ∧ G.anchorLCA Q = lca G.clusters T₀ ∧
      ∀ T ⊆ Q, #T = 3 → lca G.clusters T₀ ⊆ lca G.clusters T := by
  have hH := hG.1
  by_cases h3 : ∃ U ∈ G.clusters, #(U ∩ Q) = 3
  · -- the unbalanced case: the genes of `Q` below the upper anchor
    obtain ⟨U, hU, hU3⟩ := h3
    have hT₀Q : U ∩ Q ⊆ Q := inter_subset_right
    have hne : (U ∩ Q).Nonempty := card_pos.1 (by omega)
    have hZ := hH.lca_mem hne
    have hZQ : lca G.clusters (U ∩ Q) ∩ Q = U ∩ Q := Subset.antisymm
      (fun x hx => mem_inter.2 ⟨lca_subset hU inter_subset_left (mem_inter.1 hx).1,
        (mem_inter.1 hx).2⟩) (subset_inter (subset_lca _ _) inter_subset_right)
    have hne3 : U ∩ Q ≠ Q := fun h => by rw [h] at hU3; omega
    have hanc := root_lca_mem_anchors hG hT₀Q (by omega) hne3 hZQ
    refine ⟨U ∩ Q, hT₀Q, hU3, Subset.antisymm (lca_subset hZ (Finset.sup_le fun V hV => ?_))
      ((Finset.le_sup (f := id) hanc).trans (subset_lca _ _)), fun T hTQ hT3 => ?_⟩
    · obtain ⟨hVl, hV2, hVQ⟩ := root_lca_inter_eq_of_anchor hG hV
      have hVH := (mem_filter.1 hV).1
      rcases hH.2.2.2 V hVH _ hZ with h | h | h
      · exact h
      · have hsub : U ∩ Q ⊆ V ∩ Q := subset_inter ((subset_lca _ _).trans h) inter_subset_right
        have hlt : #(V ∩ Q) < #Q := card_lt_card
          (ssubset_of_subset_not_subset inter_subset_right fun h' => hVQ (h'.trans inter_subset_left))
        have heq : U ∩ Q = V ∩ Q := eq_of_subset_of_card_le hsub (by omega)
        change V ⊆ lca G.clusters (U ∩ Q)
        rw [← hVl, ← heq]
      · exfalso
        have hsub : V ∩ Q ⊆ Q \ (U ∩ Q) := fun x hx => mem_sdiff.2 ⟨(mem_inter.1 hx).2,
          fun hx' => disjoint_left.1 h (mem_inter.1 hx).1 (subset_lca _ _ hx')⟩
        have := card_le_card hsub
        rw [card_sdiff_of_subset hT₀Q] at this
        omega
    · have hcard := card_union_add_card_inter T (U ∩ Q)
      have hle := card_le_card (union_subset hTQ hT₀Q)
      obtain ⟨t, ht⟩ : (T ∩ (U ∩ Q)).Nonempty := card_pos.1 (by omega)
      rw [mem_inter] at ht
      have hW := hH.lca_mem ⟨t, ht.1⟩
      rcases hH.subset_or_subset_of_mem hZ hW (subset_lca _ _ ht.2) (subset_lca _ _ ht.1) with
        h | h
      · exact h
      · have hsub : T ⊆ U ∩ Q := fun x hx => by
          rw [← hZQ]
          exact mem_inter.2 ⟨h (subset_lca _ _ hx), hTQ hx⟩
        rw [eq_of_subset_of_card_le hsub (by omega)]
  · -- the balanced case: all of `Q`
    simp only [not_exists, not_and] at h3
    have hQne : Q.Nonempty := card_pos.1 (by omega)
    have hZ := hH.lca_mem hQne
    have key : ∀ T ⊆ Q, #T = 3 → lca G.clusters T = lca G.clusters Q := by
      intro T hTQ hT3
      have hW := hH.lca_mem (card_pos.1 (by omega) : T.Nonempty)
      refine Subset.antisymm (lca_mono _ hTQ) (lca_subset hW ?_)
      have h1 := card_le_card (subset_inter (subset_lca _ _) hTQ : T ⊆ lca G.clusters T ∩ Q)
      have h2 := h3 _ hW
      have : lca G.clusters T ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right
        (by have := card_le_card (inter_subset_right : lca G.clusters T ∩ Q ⊆ Q); omega)
      rw [← this]
      exact inter_subset_left
    obtain ⟨T₀, hT₀Q, hT₀3⟩ := exists_subset_card_eq (show 3 ≤ #Q by omega)
    refine ⟨T₀, hT₀Q, hT₀3, ?_, fun T hTQ hT3 => by rw [key T₀ hT₀Q hT₀3, key T hTQ hT3]⟩
    rw [key T₀ hT₀Q hT₀3]
    refine Subset.antisymm (lca_subset hZ (Finset.sup_le fun V hV => ?_)) (lca_mono _ fun q hq => ?_)
    · obtain ⟨hVl, -, -⟩ := root_lca_inter_eq_of_anchor hG hV
      change V ⊆ lca G.clusters Q
      rw [← hVl]
      exact lca_mono _ inter_subset_right
    · -- each gene of `Q` is in the anchor below a child of `lca Q`
      have hZ2 : 2 ≤ #(lca G.clusters Q) :=
        (show 2 ≤ #Q by omega).trans (card_le_card (subset_lca _ _))
      obtain ⟨B, hB, hqB⟩ := hH.exists_mem_childClusters hZ2 (subset_lca _ _ hq)
      have hBH := (mem_childClusters.1 hB).1
      have hsd := root_sdiff_mem_childClusters hG hZ hZ2 hB
      have hBQ : B ∩ Q ≠ Q := fun h => not_subset_of_ssubset (mem_childClusters.1 hB).2.1
        (lca_subset hBH (h ▸ inter_subset_left))
      have hc4 : #(B ∩ Q) < 4 := hQ ▸ card_lt_card (ssubset_of_subset_not_subset inter_subset_right
        fun h => hBQ (Subset.antisymm inter_subset_right h))
      have hc1 : 1 ≤ #(B ∩ Q) := card_pos.2 ⟨q, mem_inter.2 ⟨hqB, hq⟩⟩
      have hsplit : (lca G.clusters Q \ B) ∩ Q = Q \ B := by
        ext x
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_lca _ _ h.1, h.2⟩, h.1⟩⟩
      have hcomp := card_sdiff_add_card_inter Q B
      have h1' : #(B ∩ Q) ≠ 1 := fun h => h3 _ (mem_childClusters.1 hsd).1
        (by rw [hsplit]; rw [inter_comm] at h; omega)
      have hc2 : 2 ≤ #(B ∩ Q) := by have := h3 B hBH; omega
      have hS : lca G.clusters (B ∩ Q) ∩ Q = B ∩ Q := Subset.antisymm
        (fun x hx => mem_inter.2 ⟨lca_subset hBH inter_subset_left (mem_inter.1 hx).1,
          (mem_inter.1 hx).2⟩) (subset_inter (subset_lca _ _) inter_subset_right)
      have hanc := root_lca_mem_anchors hG inter_subset_right hc2 hBQ hS
      exact Finset.le_sup (f := id) hanc (subset_lca _ _ (mem_inter.2 ⟨hqB, hq⟩))

/-! ### Rerooting along speciations -/

omit [Fintype X] in
/-- If every internal node strictly above `C` is a speciation, the children of such a node have
disjoint species. -/
theorem root_hsp (hG : G.IsTagged) {C : Finset (Fin G.m)}
    (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true) :
    ∀ V ∈ G.clusters, 2 ≤ #V → C ⊂ V → ∀ A ∈ childClusters G.clusters V,
      ∀ B ∈ childClusters G.clusters V, A ≠ B → Disjoint (A.image G.label) (B.image G.label) :=
  fun V hV h2 hCV _ hA _ hB hAB =>
    root_of_mem_childClusters hG.binary hV h2 (hG.left_mem V hV h2) hA hB hAB
      (p := fun A' B' => Disjoint (A'.image G.label) (B'.image G.label)) (fun _ _ h => h.symm)
      (hG.disjoint_of_spec V hV h2 (hpath V (mem_filter.2 ⟨hV, h2⟩) hCV))

omit [Fintype X] in
/-- A node off the path above `C` keeps its tag. -/
theorem root_spec_reroot_of_kept (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) {U : Finset (Fin G.m)} (hU : U ∈ G.clusters) (h2 : 2 ≤ #U)
    (hk : U ⊆ C ∨ U ⊆ Cᶜ) : (G.reroot C).spec U = G.spec U := by
  have hUu := root_ne_univ_of_kept hG.binary.1 hC hCu hk
  have e : (G.reroot C).spec U = decide (∃ V ∈ G.internal, V ≠ univ ∧
      nodePartition G.clusters V = nodePartition (rerootClusters G.clusters C) U ∧
        G.spec V = true) := by
    simp only [reroot]
    exact ite_eq_right hUu
  refine e.trans ?_
  rw [root_nodePartition_reroot_of_kept hG.binary.1 hC hCu hU hk, Bool.eq_iff_iff,
    decide_eq_true_iff]
  constructor
  · rintro ⟨V, hV, hVu, heq, hVs⟩
    rwa [← root_eq_of_nodePartition_eq hG.binary.1 hU (mem_filter.1 hV).1 hUu hVu heq]
  · exact fun hs => ⟨U, mem_filter.2 ⟨hU, h2⟩, hUu, rfl, hs⟩

omit [Fintype X] in
/-- A new node of the rerooted tree, its root or a node of the path from the old root, is a
speciation. -/
theorem root_spec_reroot_of_new (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true) {U : Finset (Fin G.m)}
    (hU : U ∈ rerootClusters G.clusters C) (hnew : ¬ (U ∈ G.clusters ∧ (U ⊆ C ∨ U ⊆ Cᶜ))) :
    (G.reroot C).spec U = true := by
  rcases root_new_cases hG.binary hC hCu hU hnew with rfl | ⟨D, hD, hCD, rfl, hDu, hPu, hch⟩
  · simp [reroot]
  · have hDcu : Dᶜ ≠ univ := (compl_ne_univ_iff_nonempty D).2 (hG.binary.1.2.2.1 D hD)
    have e : (G.reroot C).spec Dᶜ = decide (∃ V ∈ G.internal, V ≠ univ ∧
        nodePartition G.clusters V = nodePartition (rerootClusters G.clusters C) Dᶜ ∧
          G.spec V = true) := by
      simp only [reroot]
      exact ite_eq_right hDcu
    refine e.trans (decide_eq_true_iff.2 ?_)
    have hP := hG.binary.1.parentCluster_mem hD hDu
    have hDP := hG.binary.1.ssubset_parentCluster hD hDu
    have hDch := hG.binary.1.mem_childClusters_parentCluster hD hDu
    have hP2 : 2 ≤ #(parentCluster G.clusters D) := by
      have := card_lt_card hDP
      have := (hG.binary.1.2.2.1 D hD).card_pos
      omega
    have hPi : parentCluster G.clusters D ∈ G.internal := mem_filter.2 ⟨hP, hP2⟩
    refine ⟨_, hPi, hPu, ?_, hpath _ hPi (Finset.ssubset_of_subset_of_ssubset hCD hDP)⟩
    rw [nodePartition, nodePartition, ite_eq_right hPu, ite_eq_right hDcu, hch,
      root_childClusters_eq_pair hG.binary hP hP2 hDch, compl_compl]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto

omit [Fintype X] in
/-- The least common ancestor of three genes keeps its tag. -/
theorem root_spec_lca_reroot_iff (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true) {T : Finset (Fin G.m)}
    (hT3 : #T = 3) :
    (G.reroot C).spec (lca (rerootClusters G.clusters C) T : Finset (Fin G.m)) = true ↔
      G.spec (lca G.clusters T) = true := by
  have hTne : T.Nonempty := card_pos.1 (by omega)
  have hz := hG.binary.1.lca_mem hTne
  have hz2 : 2 ≤ #(lca G.clusters T) := (show 2 ≤ #T by omega).trans (card_le_card (subset_lca _ _))
  by_cases h : C ⊂ lca G.clusters T
  · have hR := (root_isBinaryHierarchy_reroot hG.binary hC hCu).1
    exact iff_of_true (root_spec_reroot_of_new hG hC hCu hpath (hR.1.lca_mem hTne)
      (root_new_lca hG.binary hC h)) (hpath _ (mem_filter.2 ⟨hz, hz2⟩) h)
  · have hk := (root_kept_iff hG.binary.1 hC hz).2 h
    have e1 : (lca (rerootClusters G.clusters C) T : Finset (Fin G.m)) = lca G.clusters T :=
      root_lca_reroot_of_kept hG.binary hC hCu hTne hk
    exact Iff.of_eq (congrArg (· = true)
      ((congrArg (G.reroot C).spec e1).trans (root_spec_reroot_of_kept hG hC hCu hz hz2 hk)))

omit [Fintype X] in
/-- The rerooted tree has the same speciation-driven quartets. -/
theorem root_isSQ_reroot_iff (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true)
    {Q : Finset (Fin G.m)} : (G.reroot C).IsSQ Q ↔ G.IsSQ Q :=
  and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun _ _ => imp_congr_right fun hT3 =>
    root_spec_lca_reroot_iff hG hC hCu hpath hT3))

omit [Fintype X] in
theorem root_sqs_reroot (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true) :
    (G.reroot C).sqs = G.sqs := by
  have h : ∀ Q : Finset (Fin (G.reroot C).m), Q ∈ (G.reroot C).sqs ↔
      @id (Finset (Fin G.m)) Q ∈ G.sqs := fun Q => by
    simp only [sqs, mem_filter]
    exact and_congr Iff.rfl (root_isSQ_reroot_iff hG hC hCu hpath)
  ext Q
  exact h Q

omit [Fintype X] in
/-- The sides of `Ω(G|Q)` are the traces on `Q` of the sides of the unrooted tree of `G` that cut
`Q`. -/
theorem root_mem_geneSides (G : GeneTree X) {Q : Finset (Fin G.m)} {y : Finset X} :
    y ∈ G.geneSides Q ↔
      ∃ D ∈ unroot G.clusters, (D ∩ Q).Nonempty ∧ ¬ Q ⊆ D ∧ G.species (D ∩ Q) = y := by
  have hc : ∀ D : Finset (Fin G.m), Q \ D = Dᶜ ∩ Q := fun D => by
    ext x
    simp only [mem_sdiff, mem_inter, mem_compl]
    tauto
  have hne : ∀ D : Finset (Fin G.m), (Dᶜ ∩ Q).Nonempty ↔ ¬ Q ⊆ D := fun D => by
    rw [← hc, sdiff_nonempty]
  have hsub : ∀ D : Finset (Fin G.m), ¬ Q ⊆ Dᶜ ↔ (D ∩ Q).Nonempty := fun D => by
    rw [← hne Dᶜ, compl_compl]
  unfold geneSides
  simp only [mem_union, mem_image, mem_filter]
  constructor
  · rintro (⟨D, ⟨hD, hDQ, hQD⟩, rfl⟩ | ⟨D, ⟨hD, hDQ, hQD⟩, rfl⟩)
    · exact ⟨D, mem_unroot.2 (Or.inl ⟨hD, fun h => hQD (h ▸ subset_univ Q)⟩), hDQ, hQD, rfl⟩
    · refine ⟨Dᶜ, compl_mem_unroot.2 (mem_unroot.2 (Or.inl ⟨hD, fun h => hQD (h ▸ subset_univ Q)⟩)),
        (hne D).2 hQD, (hsub D).2 hDQ, by rw [hc]⟩
  · rintro ⟨D, hD, hDQ, hQD, rfl⟩
    rcases mem_unroot.1 hD with ⟨hD', -⟩ | ⟨hD', -⟩
    · exact Or.inl ⟨D, ⟨hD', hDQ, hQD⟩, rfl⟩
    · refine Or.inr ⟨Dᶜ, ⟨hD', (hne D).2 hQD, (hsub D).2 hDQ⟩, ?_⟩
      rw [hc, compl_compl]

omit [Fintype X] in
/-- The rerooted tree induces the same unrooted topologies on the quartets. -/
theorem root_matches_reroot_iff (hG : IsBinaryHierarchy G.clusters) {C : Finset (Fin G.m)}
    (hC : C ∈ G.clusters) (hCu : C ≠ univ) (T : Finset (Finset X)) (Q : Finset (Fin G.m)) :
    (G.reroot C).Matches T Q ↔ G.Matches T Q := by
  have hgs : (G.reroot C).geneSides Q = G.geneSides Q := by
    ext y
    have h1 := root_mem_geneSides (G.reroot C) (Q := Q) (y := y)
    have e : unroot (G.reroot C).clusters = unroot G.clusters :=
      (root_isBinaryHierarchy_reroot hG hC hCu).2
    rw [e] at h1
    exact h1.trans (root_mem_geneSides G).symm
  exact Iff.of_eq (congrArg (· = speciesSides T (G.species Q)) hgs)

omit [Fintype X] in
/-- Three genes `T` of a quartet `Q₁` give three genes of a quartet `Q₂` on the same species,
with the same species as `T`. -/
theorem root_exists_triple {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : #Q₁ = 4 ∧ #(G.species Q₁) = 4)
    (h₂ : #Q₂ = 4 ∧ #(G.species Q₂) = 4) (hs : G.species Q₁ = G.species Q₂)
    {T : Finset (Fin G.m)} (hTQ : T ⊆ Q₁) (hT3 : #T = 3) :
    ∃ T' ⊆ Q₂, #T' = 3 ∧ T.image G.label = T'.image G.label := by
  have hinj₁ : Set.InjOn G.label Q₁ := card_image_iff.1 (h₁.2.trans h₁.1.symm)
  have hinj₂ : Set.InjOn G.label Q₂ := card_image_iff.1 (h₂.2.trans h₂.1.symm)
  set T' := Q₂.filter fun y => G.label y ∈ T.image G.label
  have himg : T.image G.label = T'.image G.label := by
    ext s
    simp only [mem_image, T', mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : G.label x ∈ G.species Q₂ := hs ▸ mem_image_of_mem G.label (hTQ hx)
      obtain ⟨y, hy, hyx⟩ := mem_image.1 this
      exact ⟨y, ⟨hy, x, hx, hyx.symm⟩, hyx⟩
    · rintro ⟨y, ⟨-, x, hx, hxy⟩, rfl⟩
      exact ⟨x, hx, hxy⟩
  refine ⟨T', filter_subset _ _, ?_, himg⟩
  rw [← card_image_of_injOn (hinj₂.mono (filter_subset _ _)), ← himg,
    card_image_of_injOn (hinj₁.mono hTQ), hT3]

omit [Fintype X] [DecidableEq X] in
/-- `root_anchorLCA_spec` in the rerooted tree. -/
theorem root_anchorLCA_spec_reroot (hG : IsBinaryHierarchy G.clusters) {C : Finset (Fin G.m)}
    (hC : C ∈ G.clusters) (hCu : C ≠ univ) {Q : Finset (Fin G.m)} (hQ : #Q = 4) :
    ∃ T₀ ⊆ Q, #T₀ = 3 ∧
      (lca (rerootClusters G.clusters C) T₀ : Finset (Fin G.m)) = (G.reroot C).anchorLCA Q ∧
      ∀ T ⊆ Q, #T = 3 →
        lca (rerootClusters G.clusters C) T₀ ⊆ lca (rerootClusters G.clusters C) T := by
  obtain ⟨T₀, h1, h2, h3, h4⟩ :=
    root_anchorLCA_spec (G := G.reroot C) (root_isBinaryHierarchy_reroot hG hC hCu).1 hQ
  exact ⟨T₀, h1, h2, h3.symm, h4⟩

omit [Fintype X] [DecidableEq X] in
/-- If three genes of `Q` have their least common ancestor off the path above `C`, the anchor LCA
of `Q` is the same in the rerooted tree. -/
theorem root_anchorLCA_reroot_of_kept (hG : IsBinaryHierarchy G.clusters) {C : Finset (Fin G.m)}
    (hC : C ∈ G.clusters) (hCu : C ≠ univ) {Q : Finset (Fin G.m)} (hQ : #Q = 4)
    {T : Finset (Fin G.m)} (hTQ : T ⊆ Q) (hT3 : #T = 3) (hk : ¬ C ⊂ lca G.clusters T) :
    (G.reroot C).anchorLCA Q = G.anchorLCA Q := by
  have hR := (root_isBinaryHierarchy_reroot hG hC hCu).1
  obtain ⟨T₀, hT₀Q, hT₀3, hw, hmin⟩ := root_anchorLCA_spec hG hQ
  obtain ⟨T₀', hT₀'Q, hT₀'3, hw', hmin'⟩ := root_anchorLCA_spec_reroot hG hC hCu hQ
  rw [hw, ← hw']
  have hT₀ne : T₀.Nonempty := card_pos.1 (by omega)
  have hT₀'ne : T₀'.Nonempty := card_pos.1 (by omega)
  have hTne : T.Nonempty := card_pos.1 (by omega)
  have hkT := (root_kept_iff hG.1 hC (hG.1.lca_mem hTne)).2 hk
  have hz := hG.1.lca_mem hT₀ne
  have hk₀ : lca G.clusters T₀ ⊆ C ∨ lca G.clusters T₀ ⊆ Cᶜ := by
    rcases hkT with h | h
    · exact Or.inl ((hmin T hTQ hT3).trans h)
    · exact Or.inr ((hmin T hTQ hT3).trans h)
  have h1 : lca (rerootClusters G.clusters C) T₀' ⊆ lca G.clusters T₀ :=
    (root_lca_reroot_of_kept hG hC hCu hT₀ne hk₀) ▸ hmin' T₀ hT₀Q hT₀3
  have h2 : lca (rerootClusters G.clusters C) T₀' ∈ G.clusters :=
    root_mem_of_mem_reroot_of_subset hG.1 hz (root_ne_univ_of_kept hG.1 hC hCu hk₀)
      (hR.1.lca_mem hT₀'ne) h1
  exact Subset.antisymm h1 ((hmin T₀' hT₀'Q hT₀'3).trans (lca_subset h2 (subset_lca _ _)))

omit [Fintype X] in
/-- If every three genes of the SQ `Q₁` have their least common ancestor strictly above `C`, the
anchor LCA of an SQ `Q₂` on the same species is contained in that of `Q₁`, in `G` and in the
rerooted tree. -/
theorem root_anchorLCA_subset_of_sep (hG : G.IsTagged) {C : Finset (Fin G.m)}
    (hC : C ∈ G.clusters) (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true)
    {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁) (h₂ : G.IsSQ Q₂)
    (hs : G.species Q₁ = G.species Q₂) (hsep : ∀ T ⊆ Q₁, #T = 3 → C ⊂ lca G.clusters T) :
    G.anchorLCA Q₂ ⊆ G.anchorLCA Q₁ ∧ (G.reroot C).anchorLCA Q₂ ⊆ (G.reroot C).anchorLCA Q₁ := by
  have hsp := root_hsp hG hpath
  constructor
  · obtain ⟨T₁, hT₁Q, hT₁3, hw₁, -⟩ := root_anchorLCA_spec hG.binary h₁.1
    obtain ⟨T₂, -, -, hw₂, hmin₂⟩ := root_anchorLCA_spec hG.binary h₂.1
    obtain ⟨T, hTQ, hT3, himg⟩ := root_exists_triple ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ hs hT₁Q hT₁3
    rw [hw₁, hw₂, root_lca_eq_of_image_eq hG.binary hC hsp (card_pos.1 (by omega))
      (card_pos.1 (by omega)) himg (hsep T₁ hT₁Q hT₁3)]
    exact hmin₂ T hTQ hT3
  · obtain ⟨T₁, hT₁Q, hT₁3, hw₁, -⟩ := root_anchorLCA_spec_reroot hG.binary hC hCu h₁.1
    obtain ⟨T₂, -, -, hw₂, hmin₂⟩ := root_anchorLCA_spec_reroot hG.binary hC hCu h₂.1
    rw [← hw₁, ← hw₂]
    obtain ⟨T, hTQ, hT3, himg⟩ := root_exists_triple ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ hs hT₁Q hT₁3
    rw [root_lca_reroot_eq_of_image_eq hG.binary hC hCu hsp (card_pos.1 (by omega))
      (card_pos.1 (by omega)) himg (hsep T₁ hT₁Q hT₁3)]
    exact hmin₂ T hTQ hT3

omit [Fintype X] in
/-- Two SQs on the same species have the same anchor LCA in the rerooted tree exactly when they
have the same anchor LCA in `G`. -/
theorem root_anchorLCA_reroot_iff (hG : G.IsTagged) {C : Finset (Fin G.m)}
    (hC : C ∈ G.clusters) (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true)
    {Q₁ Q₂ : Finset (Fin G.m)} (h₁ : G.IsSQ Q₁) (h₂ : G.IsSQ Q₂)
    (hs : G.species Q₁ = G.species Q₂) :
    (G.reroot C).anchorLCA Q₁ = (G.reroot C).anchorLCA Q₂ ↔ G.anchorLCA Q₁ = G.anchorLCA Q₂ := by
  have hsp := root_hsp hG hpath
  by_cases hA : ∃ T ⊆ Q₁, #T = 3 ∧ ¬ C ⊂ lca G.clusters T
  · obtain ⟨T, hTQ, hT3, hk⟩ := hA
    obtain ⟨T', hT'Q, hT'3, himg⟩ := root_exists_triple ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ hs hTQ hT3
    have hk' : ¬ C ⊂ lca G.clusters T' := fun h => hk (root_ssubset_lca_of_image_eq hG.binary hC
      hsp (card_pos.1 (by omega)) (card_pos.1 (by omega)) himg.symm h)
    rw [root_anchorLCA_reroot_of_kept hG.binary hC hCu h₁.1 hTQ hT3 hk,
      root_anchorLCA_reroot_of_kept hG.binary hC hCu h₂.1 hT'Q hT'3 hk']
    exact Iff.rfl
  · simp only [not_exists, not_and, not_not] at hA
    have hB : ∀ T ⊆ Q₂, #T = 3 → C ⊂ lca G.clusters T := by
      intro T hTQ hT3
      obtain ⟨T', hT'Q, hT'3, himg⟩ :=
        root_exists_triple ⟨h₂.1, h₂.2.1⟩ ⟨h₁.1, h₁.2.1⟩ hs.symm hTQ hT3
      exact root_ssubset_lca_of_image_eq hG.binary hC hsp (card_pos.1 (by omega))
        (card_pos.1 (by omega)) himg.symm (hA T' hT'Q hT'3)
    obtain ⟨a₁, b₁⟩ := root_anchorLCA_subset_of_sep hG hC hCu hpath h₁ h₂ hs hA
    obtain ⟨a₂, b₂⟩ := root_anchorLCA_subset_of_sep hG hC hCu hpath h₂ h₁ hs.symm hB
    exact iff_of_true (Subset.antisymm b₂ b₁) (Subset.antisymm a₂ a₁)

omit [Fintype X] [DecidableEq X] in
/-- Two maps that identify the same elements of `S` have images with the same number of
elements. -/
theorem root_card_image_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {S : Finset α}
    {f : α → β} {g : α → γ} (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    #(S.image f) = #(S.image g) := by
  set P := S.image fun x => (f x, g x)
  have h1 : P.image Prod.fst = S.image f := by rw [image_image]; rfl
  have h2 : P.image Prod.snd = S.image g := by rw [image_image]; rfl
  have e1 : #(P.image Prod.fst) = #P := card_image_of_injOn fun p hp q hq hpq => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    exact Prod.ext hpq ((h x hx y hy).1 hpq)
  have e2 : #(P.image Prod.snd) = #P := card_image_of_injOn fun p hp q hq hpq => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    exact Prod.ext ((h x hx y hy).2 hpq) hpq
  rw [← h1, ← h2, e1, e2]

omit [Fintype X] in
/-- The rerooted tree is a tagged tree. -/
theorem root_isTagged_reroot (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true) :
    (G.reroot C).IsTagged := by
  have hH := hG.binary
  have hR := (root_isBinaryHierarchy_reroot hH hC hCu).1
  have hsp := root_hsp hG hpath
  have hCR := root_mem_reroot_of_kept hH.1 hC hCu hC (Or.inl Subset.rfl)
  have hCcR := root_compl_mem_reroot hC hCu
  have hleft : ∀ U ∈ rerootClusters G.clusters C, 2 ≤ #U →
      (G.reroot C).left U ∈ childClusters (rerootClusters G.clusters C) U := by
    intro U hU h2
    by_cases hUu : U = univ
    · have e : (G.reroot C).left U = C := by
        simp only [reroot]
        exact ite_eq_left hUu
      rw [e, hUu, hR.1.childClusters_eq_pair hCR hCcR disjoint_compl_right (union_compl C)]
      exact mem_insert_self _ _
    · have hne : (childClusters (rerootClusters G.clusters C) U).Nonempty :=
        card_pos.1 (lt_of_lt_of_le two_pos (hR.1.two_le_card_childClusters h2))
      have e : (G.reroot C).left U = hne.choose := by simp [reroot, hUu, hne]
      rw [e]
      exact hne.choose_spec
  have hdisj : ∀ U : Finset (Fin G.m), U ∈ rerootClusters G.clusters C → 2 ≤ #U →
      (G.reroot C).spec U = true → Disjoint (((G.reroot C).left U).image G.label)
        ((U \ (G.reroot C).left U).image G.label) := by
    intro U hU h2 hs
    have hA := hleft U hU h2
    have key : ∀ A ∈ childClusters (rerootClusters G.clusters C) U,
        ∀ B ∈ childClusters (rerootClusters G.clusters C) U, A ≠ B →
          Disjoint (A.image G.label) (B.image G.label) := by
      by_cases hk : U ∈ G.clusters ∧ (U ⊆ C ∨ U ⊆ Cᶜ)
      · rw [root_childClusters_reroot_of_kept hH.1 hC hCu hk.1 hk.2]
        have hsU : G.spec U = true := by
          rw [← root_spec_reroot_of_kept hG hC hCu hk.1 h2 hk.2]
          exact hs
        intro A hA' B hB' hAB
        exact root_of_mem_childClusters hH hk.1 h2 (hG.left_mem U hk.1 h2) hA' hB' hAB
          (p := fun A' B' => Disjoint (A'.image G.label) (B'.image G.label)) (fun _ _ h => h.symm)
          (hG.disjoint_of_spec U hk.1 h2 hsU)
      · intro A hA' B hB' hAB
        exact root_new_disjoint hH hC hCu hsp hU hk hA' hB' hAB
    exact key _ hA _ (root_sdiff_mem_childClusters hR hU h2 hA) (root_ne_sdiff hR.1 hA)
  exact ⟨hR, hleft, hdisj⟩

omit [Fintype X] in
/-- **The classes stay the same** (`claim1:classes`, the supplement's sketch of Claim 1). If every
internal node strictly above the cluster `C` is a speciation, the rerooted tree has the same SQs, and
two SQs are equivalent in it exactly when they are equivalent in `G`. -/
theorem claim1_classes (hG : G.IsTagged) {C : Finset (Fin G.m)}
    (hC : C ∈ G.clusters) (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true)
    (Q₁ Q₂ : Finset (Fin G.m)) :
    ((G.reroot C).IsSQ Q₁ ↔ G.IsSQ Q₁) ∧
      (G.IsSQ Q₁ → G.IsSQ Q₂ → ((G.reroot C).Equivalent Q₁ Q₂ ↔ G.Equivalent Q₁ Q₂)) :=
  ⟨root_isSQ_reroot_iff hG hC hCu hpath, fun h₁ h₂ =>
    and_congr_right fun hs => root_anchorLCA_reroot_iff hG hC hCu hpath h₁ h₂ hs⟩

omit [Fintype X] in
/-- The rerooted tree has the same per-locus score: its SQs and their topologies are those of `G`,
and its classes of SQs are those of `G` (`claim1_classes`). -/
theorem root_plScore_reroot (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true)
    (T : Finset (Finset X)) : (G.reroot C).plScore T = G.plScore T := by
  have hS' : ∀ Q : Finset (Fin (G.reroot C).m),
      Q ∈ (G.reroot C).sqs.filter ((G.reroot C).Matches T) ↔
        @id (Finset (Fin G.m)) Q ∈ G.sqs.filter (G.Matches T) := fun Q => by
    rw [mem_filter, mem_filter, root_sqs_reroot hG hC hCu hpath]
    exact and_congr Iff.rfl (root_matches_reroot_iff hG.binary hC hCu T Q)
  have hS : (G.reroot C).sqs.filter ((G.reroot C).Matches T) = G.sqs.filter (G.Matches T) := by
    ext Q
    exact hS' Q
  have hmem : ∀ {Q : Finset (Fin G.m)}, Q ∈ G.sqs.filter (G.Matches T) → G.IsSQ Q :=
    fun hQ => (mem_filter.1 (mem_filter.1 hQ).1).2
  unfold plScore
  rw [hS]
  refine root_card_image_congr fun Q₁ hQ₁ Q₂ hQ₂ => ?_
  have h₁ := hmem hQ₁
  have h₂ := hmem hQ₂
  simp only [Prod.mk.injEq]
  exact (claim1_classes hG hC hCu hpath Q₁ Q₂).2 h₁ h₂

omit [Fintype X] in
/-- **Claim 1, the supplement's form** (`claim1:general`). If every internal node strictly above the cluster
`C` is a speciation (the upper end of the branch above `C` and the path from it to the root),
rerooting `G` on the branch above `C` gives a tagged tree with the same per-locus score with respect
to every species tree. -/
theorem claim1_general (hG : G.IsTagged) {C : Finset (Fin G.m)} (hC : C ∈ G.clusters)
    (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true) :
    (G.reroot C).IsTagged ∧ ∀ T : Finset (Finset X), (G.reroot C).plScore T = G.plScore T :=
  ⟨root_isTagged_reroot hG hC hCu hpath, root_plScore_reroot hG hC hCu hpath⟩

omit [Fintype X] in
/-- **Claim 1** (`claim1`). If all the nodes on the path between the root and the node `U` are tagged
as speciations, rerooting `G` on any branch of that path, the branch above a cluster `C` with
`U ⊆ C ≠ S`, gives a tagged tree with the same per-locus score with respect to every species tree.
The proof does not use that `U` is a node: it holds for every set `U` of genes. -/
theorem claim1 (hG : G.IsTagged) {U C : Finset (Fin G.m)}
    (hpath : ∀ V ∈ G.internal, U ⊆ V → G.spec V = true) (hC : C ∈ G.clusters) (hUC : U ⊆ C)
    (hCu : C ≠ univ) :
    (G.reroot C).IsTagged ∧ ∀ T : Finset (Finset X), (G.reroot C).plScore T = G.plScore T :=
  claim1_general hG hC hCu fun V hV hCV => hpath V hV (hUC.trans hCV.subset)

end GeneTree

end AstralPro
