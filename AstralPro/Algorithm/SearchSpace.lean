module

public import AstralPro.Algorithm.Theorem1
import Phylogenetics.Hierarchy.Counts

/-!
# Algorithm 2: the search space `X`

Zhang et al. 2020, "Search Space" and the supplement's Algorithm 2. `SampleFull` splits the genes of a
gene tree below its highest duplications, keeping the genes to the left of each highest duplication on
one side and those to its right on the other, until each part has one gene per species; its set part
`F` is the trees on species of the parts (`sampleFull`). `BuildX` adds to the bipartitions that
ASTRAL-III's methods build from a sample of these trees the bipartitions of the trees of `F`,
completed by ASTRAL-III's tree completion (`buildX`).

The randomized parts of Algorithm 2 (the multiset `I`, `SampleExtra`) only feed ASTRAL-III's methods,
which this paper does not specify: their output is any set `𝒳₃` of bipartitions, and the completion is
any map on rooted trees. The size of `X` (`card_buildX_le`) needs a completion whose values are
binary trees on all the species, and consistency (`theorem2_buildX`) one that leaves a binary tree on
all the species unchanged. A completion that adds the missing species to a binary tree, and
returns a fixed binary tree on all the species on any other input, has both properties. The
statements hold for all such choices.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GeneTree

variable (G : GeneTree X)

/-- The nodes of `G_A`, the tree `G` restricted to the genes `A` with its nodes of degree two removed:
the internal nodes of `G` both of whose children meet `A`. -/
def restrictNodes (A : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  G.internal.filter fun U => ∀ C ∈ childClusters G.clusters U, (C ∩ A).Nonempty

/-- The highest ancestors in `G_A` of the gene `a` tagged as duplications: the maximal duplication
nodes of `G_A` above `a` (at most one). -/
def highestDups (A : Finset (Fin G.m)) (a : Fin G.m) : Finset (Finset (Fin G.m)) :=
  (G.restrictNodes A).filter fun U => a ∈ U ∧ G.spec U = false ∧
    ∀ V ∈ G.restrictNodes A, a ∈ V → G.spec V = false → V ⊆ U

/-- `A_l`: the genes of `A` with no duplication above them in `G_A`, or to the left of the highest
one. -/
def leftPart (A : Finset (Fin G.m)) : Finset (Fin G.m) :=
  A.filter fun a => ∀ p ∈ G.highestDups A a, a ∈ G.left p

/-- `A_r`: the genes of `A` with no duplication above them in `G_A`, or to the right of the highest
one. -/
def rightPart (A : Finset (Fin G.m)) : Finset (Fin G.m) :=
  A.filter fun a => ∀ p ∈ G.highestDups A a, a ∈ G.right p

/-- The set part of `SampleFull(G, A, c)`: `{Ω(G|A)}` when the genes of `A` are in distinct species,
and otherwise the union of the sets for `A_l` and `A_r`. -/
def sampleFull (A : Finset (Fin G.m)) : Finset (Finset (Finset X)) :=
  if #(G.species A) = #A then {G.speciesClusters A}
  else if #(G.leftPart A) < #A ∧ #(G.rightPart A) < #A then
    sampleFull (G.leftPart A) ∪ sampleFull (G.rightPart A)
  else ∅
termination_by #A
decreasing_by all_goals omega

/-- The multiset part of `SampleFull(G, A, c)`: `Ω(G|A)` repeated `2^c` times when the genes of `A`
are in distinct species; otherwise, with `c > 0`, the union of the multisets of `A_l` and `A_r` with
`c - 1`, and with `c = 0` the multiset of one of them, which the algorithm picks at random with
probability `1/2` and `pick A` names (`true` for `A_l`). -/
def sampleFullMulti (pick : Finset (Fin G.m) → Bool) (A : Finset (Fin G.m)) (c : ℕ) :
    Multiset (Finset (Finset X)) :=
  if #(G.species A) = #A then Multiset.replicate (2 ^ c) (G.speciesClusters A)
  else if #(G.leftPart A) < #A ∧ #(G.rightPart A) < #A then
    if c = 0 then
      (if pick A then sampleFullMulti pick (G.leftPart A) 0
        else sampleFullMulti pick (G.rightPart A) 0)
    else sampleFullMulti pick (G.leftPart A) (c - 1) + sampleFullMulti pick (G.rightPart A) (c - 1)
  else 0
termination_by #A
decreasing_by all_goals omega

/-- The duplication nodes of `G`. -/
def dups : Finset (Finset (Fin G.m)) := G.internal.filter fun U => G.spec U = false

end GeneTree

/-- `BuildX`: the bipartitions `𝒳₃` that ASTRAL-III's methods build, with the bipartitions of the trees
of `F`, each completed to a rooted tree on all the species by `complete`. -/
def buildX {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳₃ : Finset (Finset (Finset X)))
    (complete : Finset (Finset X) → Finset (Finset X)) : Finset (Finset (Finset X)) :=
  𝒳₃ ∪ univ.biUnion fun i =>
    ((𝒢 i).sampleFull univ).biUnion fun t =>
      ((unroot (complete t)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty).image Astral.bipartition

namespace GeneTree

variable {G : GeneTree X}

/-! ### The recursion of `SampleFull`

The duplication nodes of `G_A` above a gene are nested, so a gene below a duplication node of `G_A`
has a highest one, and every gene of `A` below that node has the same highest duplication. When two
genes of `A` share a species, their least common ancestor is a duplication node of `G_A`; each
highest duplication `p` then has genes of `A` on its left, which go to `A_l` only, and genes on its
right, which go to `A_r` only. -/

omit [Fintype X] in
/-- The children of an internal node `U` of a tagged tree are its left child and its right child
`U \ left U`. -/
theorem search_childClusters_eq (hG : G.IsTagged) {U : Finset (Fin G.m)} (hU : U ∈ G.internal) :
    childClusters G.clusters U = {G.left U, G.right U} := by
  obtain ⟨hU, hU2⟩ := mem_filter.1 hU
  obtain ⟨B, hB, C, hC, hBC, hBCU⟩ := hG.binary.2 U hU hU2
  have hch := hG.binary.1.childClusters_eq_pair hB hC hBC hBCU
  have hl := hG.left_mem U hU hU2
  rw [hch, mem_insert, mem_singleton] at hl
  rcases hl with h | h
  · have : G.right U = C := by
      rw [GeneTree.right, h, ← hBCU, union_sdiff_left, sdiff_eq_self_of_disjoint hBC.symm]
    rw [hch, h, this]
  · have : G.right U = B := by
      rw [GeneTree.right, h, ← hBCU, union_sdiff_right, sdiff_eq_self_of_disjoint hBC]
    rw [hch, h, this, pair_comm]

omit [Fintype X] in
private theorem left_mem_children (hG : G.IsTagged) {U : Finset (Fin G.m)} (hU : U ∈ G.internal) :
    G.left U ∈ childClusters G.clusters U := by
  rw [search_childClusters_eq hG hU]; exact mem_insert_self _ _

omit [Fintype X] in
private theorem right_mem_children (hG : G.IsTagged) {U : Finset (Fin G.m)} (hU : U ∈ G.internal) :
    G.right U ∈ childClusters G.clusters U := by
  rw [search_childClusters_eq hG hU]; exact mem_insert_of_mem (mem_singleton_self _)

omit [Fintype X] [DecidableEq X] in
private theorem not_mem_right {U : Finset (Fin G.m)} {a : Fin G.m} (ha : a ∈ G.left U) :
    a ∉ G.right U := fun h => (mem_sdiff.1 h).2 ha

omit [Fintype X] [DecidableEq X] in
private theorem not_mem_left {U : Finset (Fin G.m)} {a : Fin G.m} (ha : a ∈ G.right U) :
    a ∉ G.left U := (mem_sdiff.1 ha).2

omit [Fintype X] [DecidableEq X] in
private theorem mem_left_or_right {U : Finset (Fin G.m)} {a : Fin G.m} (ha : a ∈ U) :
    a ∈ G.left U ∨ a ∈ G.right U := by
  by_cases h : a ∈ G.left U
  · exact Or.inl h
  · exact Or.inr (mem_sdiff.2 ⟨ha, h⟩)

omit [Fintype X] in
/-- A node of `G_A`: an internal node of `G` both of whose children meet `A`. -/
private theorem mem_restrictNodes (hG : G.IsTagged) {A U : Finset (Fin G.m)} :
    U ∈ G.restrictNodes A ↔
      U ∈ G.internal ∧ (G.left U ∩ A).Nonempty ∧ (G.right U ∩ A).Nonempty := by
  unfold restrictNodes
  rw [mem_filter]
  refine and_congr_right fun hU => ?_
  rw [search_childClusters_eq hG hU]
  simp

omit [Fintype X] [DecidableEq X] in
private theorem restrictNodes_mono {A B : Finset (Fin G.m)} (h : A ⊆ B) :
    G.restrictNodes A ⊆ G.restrictNodes B := by
  intro U hU
  obtain ⟨hU, hC⟩ := mem_filter.1 hU
  exact mem_filter.2 ⟨hU, fun C hCU => (hC C hCU).mono (inter_subset_inter_left h)⟩

omit [Fintype X] [DecidableEq X] in
private theorem restrictNodes_subset (A : Finset (Fin G.m)) : G.restrictNodes A ⊆ G.internal :=
  filter_subset _ _

omit [Fintype X] [DecidableEq X] in
private theorem mem_clusters_of_mem_internal {U : Finset (Fin G.m)} (hU : U ∈ G.internal) :
    U ∈ G.clusters := (mem_filter.1 hU).1

omit [Fintype X] [DecidableEq X] in
/-- A gene has at most one highest duplication. -/
private theorem highestDups_eq {A p q : Finset (Fin G.m)} {a : Fin G.m}
    (hp : p ∈ G.highestDups A a) (hq : q ∈ G.highestDups A a) : p = q := by
  obtain ⟨hpA, hap, hsp, hpmax⟩ := mem_filter.1 hp
  obtain ⟨hqA, haq, hsq, hqmax⟩ := mem_filter.1 hq
  exact Subset.antisymm (hqmax p hpA hap hsp) (hpmax q hqA haq hsq)

omit [Fintype X] in
/-- A duplication node `V` of `G_A` above `a` lies below the highest duplication above `a`. -/
private theorem exists_highestDup (hG : G.IsTagged) {A V : Finset (Fin G.m)} {a : Fin G.m}
    (hV : V ∈ G.restrictNodes A) (haV : a ∈ V) (hsV : G.spec V = false) :
    ∃ p ∈ G.highestDups A a, V ⊆ p := by
  set S := (G.restrictNodes A).filter fun U => a ∈ U ∧ G.spec U = false
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image card ⟨V, mem_filter.2 ⟨hV, haV, hsV⟩⟩
  obtain ⟨hpA, hap, hsp⟩ := mem_filter.1 hp
  have hle : ∀ W ∈ G.restrictNodes A, a ∈ W → G.spec W = false → W ⊆ p := by
    intro W hW haW hsW
    rcases hG.binary.1.subset_or_subset_of_mem
      (mem_clusters_of_mem_internal (restrictNodes_subset A hW))
      (mem_clusters_of_mem_internal (restrictNodes_subset A hpA)) haW hap with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmax W (mem_filter.2 ⟨hW, haW, hsW⟩))).symm ▸ Subset.rfl
  exact ⟨p, mem_filter.2 ⟨hpA, hap, hsp, hle⟩, hle V hV haV hsV⟩

omit [Fintype X] in
/-- The highest duplication above `a` is the highest duplication above every gene below it. -/
private theorem highestDups_of_mem (hG : G.IsTagged) {A p : Finset (Fin G.m)} {a b : Fin G.m}
    (hp : p ∈ G.highestDups A a) (hb : b ∈ p) : p ∈ G.highestDups A b := by
  obtain ⟨hpA, hap, hsp, hpmax⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨hpA, hb, hsp, fun V hV hbV hsV => ?_⟩
  rcases hG.binary.1.subset_or_subset_of_mem
    (mem_clusters_of_mem_internal (restrictNodes_subset A hV))
    (mem_clusters_of_mem_internal (restrictNodes_subset A hpA)) hbV hb with h | h
  · exact h
  · exact hpmax V hV (h hap) hsV

omit [Fintype X] [DecidableEq X] in
private theorem mem_leftPart_of {A p : Finset (Fin G.m)} {b : Fin G.m} (hbA : b ∈ A)
    (hp : p ∈ G.highestDups A b) (hb : b ∈ G.left p) : b ∈ G.leftPart A :=
  mem_filter.2 ⟨hbA, fun _ hq => highestDups_eq hp hq ▸ hb⟩

omit [Fintype X] [DecidableEq X] in
private theorem mem_rightPart_of {A p : Finset (Fin G.m)} {b : Fin G.m} (hbA : b ∈ A)
    (hp : p ∈ G.highestDups A b) (hb : b ∈ G.right p) : b ∈ G.rightPart A :=
  mem_filter.2 ⟨hbA, fun _ hq => highestDups_eq hp hq ▸ hb⟩

omit [Fintype X] [DecidableEq X] in
private theorem notMem_leftPart_of {A p : Finset (Fin G.m)} {b : Fin G.m}
    (hp : p ∈ G.highestDups A b) (hb : b ∈ G.right p) : b ∉ G.leftPart A :=
  fun h => not_mem_left hb ((mem_filter.1 h).2 p hp)

omit [Fintype X] [DecidableEq X] in
private theorem notMem_rightPart_of {A p : Finset (Fin G.m)} {b : Fin G.m}
    (hp : p ∈ G.highestDups A b) (hb : b ∈ G.left p) : b ∉ G.rightPart A :=
  fun h => not_mem_right hb ((mem_filter.1 h).2 p hp)

omit [Fintype X] in
/-- If two genes of `A` are in the same species, some gene of `A` has a highest duplication: the
least common ancestor of the two genes is a node of `G_A`, and a duplication, since its children
share a species. -/
private theorem exists_highestDup_of_card_ne (hG : G.IsTagged) {A : Finset (Fin G.m)}
    (hA : #(G.species A) ≠ #A) : ∃ a ∈ A, ∃ p, p ∈ G.highestDups A a := by
  have hlt : #(G.species A) < #A := lt_of_le_of_ne card_image_le hA
  obtain ⟨a, ha, b, hb, hab, hl⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := G.label) (fun x hx => mem_image_of_mem G.label hx)
  have hH := hG.binary.1
  set U := lca G.clusters {a, b}
  have hUc : U ∈ G.clusters := hH.lca_mem (insert_nonempty a {b})
  have habU : ({a, b} : Finset (Fin G.m)) ⊆ U := subset_lca _ _
  have hU2 : 2 ≤ #U := (card_pair hab).symm.le.trans (card_le_card habU)
  have hUi : U ∈ G.internal := mem_filter.2 ⟨hUc, hU2⟩
  have haU : a ∈ U := habU (mem_insert_self a {b})
  have hbU : b ∈ U := habU (mem_insert_of_mem (mem_singleton_self b))
  -- `a` and `b` are in different children of `U`
  have hnot : ∀ C ∈ childClusters G.clusters U, a ∈ C → b ∈ C → False := by
    intro C hC haC hbC
    obtain ⟨hCc, hCU, -⟩ := mem_childClusters.1 hC
    have : U ⊆ C := lca_subset hCc (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact haC
      · rw [mem_singleton.1 hx]; exact hbC)
    exact not_subset_of_ssubset hCU this
  have hsplit : (a ∈ G.left U ∧ b ∈ G.right U) ∨ (b ∈ G.left U ∧ a ∈ G.right U) := by
    rcases mem_left_or_right (G := G) haU with ha' | ha' <;>
      rcases mem_left_or_right (G := G) hbU with hb' | hb'
    · exact (hnot _ (left_mem_children hG hUi) ha' hb').elim
    · exact Or.inl ⟨ha', hb'⟩
    · exact Or.inr ⟨hb', ha'⟩
    · exact (hnot _ (right_mem_children hG hUi) ha' hb').elim
  have hUA : U ∈ G.restrictNodes A := by
    rw [mem_restrictNodes hG]
    rcases hsplit with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · exact ⟨hUi, ⟨a, mem_inter.2 ⟨ha', ha⟩⟩, ⟨b, mem_inter.2 ⟨hb', hb⟩⟩⟩
    · exact ⟨hUi, ⟨b, mem_inter.2 ⟨hb', hb⟩⟩, ⟨a, mem_inter.2 ⟨ha', ha⟩⟩⟩
  have hsU : G.spec U = false := by
    by_contra hs
    have hd := hG.disjoint_of_spec U hUc hU2 (by simpa using hs)
    rcases hsplit with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · exact disjoint_left.1 hd (mem_image_of_mem G.label ha')
        (hl ▸ mem_image_of_mem G.label hb')
    · exact disjoint_left.1 hd (mem_image_of_mem G.label hb')
        (hl ▸ mem_image_of_mem G.label ha')
  obtain ⟨p, hp, -⟩ := exists_highestDup hG hUA haU hsU
  exact ⟨a, ha, p, hp⟩

omit [Fintype X] in
/-- Splitting below a highest duplication `p` of `G_A`: some gene of `A` is to the left of `p` and
some to its right, each with the highest duplication `p`; so `A_l` and `A_r` are nonempty and
smaller than `A`. -/
private theorem parts_of_highestDup (hG : G.IsTagged) {A p : Finset (Fin G.m)} {a : Fin G.m}
    (hp : p ∈ G.highestDups A a) :
    (∃ b ∈ A, b ∈ G.left p ∧ p ∈ G.highestDups A b) ∧
      ∃ c ∈ A, c ∈ G.right p ∧ p ∈ G.highestDups A c := by
  obtain ⟨-, ⟨b, hb⟩, ⟨c, hc⟩⟩ := (mem_restrictNodes hG).1 (mem_filter.1 hp).1
  obtain ⟨hbl, hbA⟩ := mem_inter.1 hb
  obtain ⟨hcr, hcA⟩ := mem_inter.1 hc
  have hpi := restrictNodes_subset A (mem_filter.1 hp).1
  have hlp : G.left p ⊆ p := (mem_childClusters.1 (left_mem_children hG hpi)).2.1.subset
  have hrp : G.right p ⊆ p := sdiff_subset
  exact ⟨⟨b, hbA, hbl, highestDups_of_mem hG hp (hlp hbl)⟩,
    ⟨c, hcA, hcr, highestDups_of_mem hG hp (hrp hcr)⟩⟩

/-- The duplication nodes of `G_A`. -/
private def dupNodes (G : GeneTree X) (A : Finset (Fin G.m)) : Finset (Finset (Fin G.m)) :=
  (G.restrictNodes A).filter fun U => G.spec U = false

omit [Fintype X] in
/-- The duplication nodes of `G_{A_l}` and of `G_{A_r}` are distinct duplication nodes of `G_A`
other than the highest duplications: `D(A_l) + D(A_r) + 1 ≤ D(A)`. -/
private theorem card_dupNodes_parts (hG : G.IsTagged) {A p : Finset (Fin G.m)} {a : Fin G.m}
    (hp : p ∈ G.highestDups A a) :
    #(dupNodes G (G.leftPart A)) + #(dupNodes G (G.rightPart A)) + 1 ≤ #(dupNodes G A) := by
  have hAl : G.leftPart A ⊆ A := filter_subset _ _
  have hAr : G.rightPart A ⊆ A := filter_subset _ _
  obtain ⟨hpA, -, hsp, -⟩ := mem_filter.1 hp
  -- `p` is a node of neither `G_{A_l}` nor `G_{A_r}`
  have hpl : p ∉ G.restrictNodes (G.leftPart A) := by
    intro h
    obtain ⟨-, -, ⟨d, hd⟩⟩ := (mem_restrictNodes hG).1 h
    obtain ⟨hdr, hdl⟩ := mem_inter.1 hd
    have hdp := highestDups_of_mem hG hp (sdiff_subset hdr)
    exact notMem_leftPart_of hdp hdr hdl
  have hpr : p ∉ G.restrictNodes (G.rightPart A) := by
    intro h
    obtain ⟨hpi, ⟨d, hd⟩, -⟩ := (mem_restrictNodes hG).1 h
    obtain ⟨hdl, hdr⟩ := mem_inter.1 hd
    have hlp : G.left p ⊆ p := (mem_childClusters.1 (left_mem_children hG hpi)).2.1.subset
    have hdp := highestDups_of_mem hG hp (hlp hdl)
    exact notMem_rightPart_of hdp hdl hdr
  -- no duplication node is in both
  have hdisj : Disjoint (dupNodes G (G.leftPart A)) (dupNodes G (G.rightPart A)) := by
    rw [disjoint_left]
    intro U hUl hUr
    obtain ⟨hUl, hsU⟩ := mem_filter.1 hUl
    have hUr := (mem_filter.1 hUr).1
    obtain ⟨hUi, ⟨d, hd⟩, -⟩ := (mem_restrictNodes hG).1 hUl
    obtain ⟨-, ⟨e, he⟩, -⟩ := (mem_restrictNodes hG).1 hUr
    obtain ⟨hdU, hdl⟩ := mem_inter.1 hd
    obtain ⟨heU, her⟩ := mem_inter.1 he
    have hlU := left_mem_children hG hUi
    have hlUs : G.left U ⊂ U := (mem_childClusters.1 hlU).2.1
    -- the highest duplication `q` above the genes of `U`
    obtain ⟨q, hq, hUq⟩ := exists_highestDup hG (restrictNodes_mono hAl hUl)
      (hlUs.subset hdU) hsU
    have hqe := highestDups_of_mem hG hq (hUq (hlUs.subset heU))
    have hqi := restrictNodes_subset A (mem_filter.1 hq).1
    have hdq : G.left U ⊂ q := hlUs.trans_le hUq
    obtain ⟨C, hC, hlC⟩ := hG.binary.1.exists_mem_childClusters_superset
      (mem_childClusters.1 hlU).1 hdq
    rw [search_childClusters_eq hG hqi, mem_insert, mem_singleton] at hC
    have hdq' : d ∈ G.left q := (mem_filter.1 hdl).2 q hq
    have heq' : e ∈ G.right q := (mem_filter.1 her).2 q hqe
    rcases hC with rfl | rfl
    · exact not_mem_left heq' (hlC heU)
    · exact not_mem_right hdq' (hlC hdU)
  have hsub : dupNodes G (G.leftPart A) ∪ dupNodes G (G.rightPart A) ⊆ (dupNodes G A).erase p := by
    intro U hU
    rcases mem_union.1 hU with hU | hU
    · obtain ⟨hU, hsU⟩ := mem_filter.1 hU
      exact mem_erase.2 ⟨fun h => hpl (h ▸ hU), mem_filter.2 ⟨restrictNodes_mono hAl hU, hsU⟩⟩
    · obtain ⟨hU, hsU⟩ := mem_filter.1 hU
      exact mem_erase.2 ⟨fun h => hpr (h ▸ hU), mem_filter.2 ⟨restrictNodes_mono hAr hU, hsU⟩⟩
  have hpD : p ∈ dupNodes G A := mem_filter.2 ⟨hpA, hsp⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hpD] at hcard
  have hpos : 0 < #(dupNodes G A) := card_pos.2 ⟨p, hpD⟩
  omega

omit [Fintype X] in
/-- `#SampleFull(A) ≤ D(A) + 1`, with `D(A)` the number of duplication nodes of `G_A`, by strong
induction on `#A`: `#SampleFull(A) ≤ (D(A_l) + 1) + (D(A_r) + 1) ≤ D(A) + 1`. -/
private theorem card_sampleFull_le_dupNodes (hG : G.IsTagged) :
    ∀ n, ∀ A : Finset (Fin G.m), #A = n → #(G.sampleFull A) ≤ #(dupNodes G A) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn
    rw [sampleFull.eq_1]
    split_ifs with h1 h2
    · simp
    · obtain ⟨a, -, p, hp⟩ := exists_highestDup_of_card_ne hG h1
      have hl := ih _ (hn ▸ h2.1) _ rfl
      have hr := ih _ (hn ▸ h2.2) _ rfl
      have := card_dupNodes_parts hG hp
      have := card_union_le (G.sampleFull (G.leftPart A)) (G.sampleFull (G.rightPart A))
      omega
    · simp

omit [Fintype X] in
/-- **The trees of `SampleFull` on a nonempty set of genes**: each is the tree on species of a
nonempty set of genes in distinct species. By strong induction on `#A`: the parts `A_l` and `A_r`
are nonempty subsets of `A`. -/
theorem search_sampleFull_spec (hG : G.IsTagged) {A : Finset (Fin G.m)} (hA : A.Nonempty)
    {t : Finset (Finset X)} (ht : t ∈ G.sampleFull A) :
    ∃ B ⊆ A, B.Nonempty ∧ #(G.species B) = #B ∧ t = G.speciesClusters B := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rw [sampleFull.eq_1] at ht
    split_ifs at ht with h1 h2
    · exact ⟨A, Subset.rfl, hA, h1, mem_singleton.1 ht⟩
    · obtain ⟨a, -, p, hp⟩ := exists_highestDup_of_card_ne hG h1
      obtain ⟨⟨b, hbA, hbl, hbp⟩, ⟨c, hcA, hcr, hcp⟩⟩ := parts_of_highestDup hG hp
      rcases mem_union.1 ht with ht | ht
      · obtain ⟨B, hB, hBne, hBs, rfl⟩ :=
          ih _ (hn ▸ h2.1) ⟨b, mem_leftPart_of hbA hbp hbl⟩ ht rfl
        exact ⟨B, hB.trans (filter_subset _ _), hBne, hBs, rfl⟩
      · obtain ⟨B, hB, hBne, hBs, rfl⟩ :=
          ih _ (hn ▸ h2.2) ⟨c, mem_rightPart_of hcA hcp hcr⟩ ht rfl
        exact ⟨B, hB.trans (filter_subset _ _), hBne, hBs, rfl⟩
    · simp at ht

omit [Fintype X] in
/-- A tagged tree on `m` genes has `m - 1` internal nodes: fewer than `m`. -/
theorem search_card_internal_lt (hG : G.IsTagged) : #G.internal + 1 ≤ G.m := by
  have hc := counts_card_eq hG.binary
  rw [Fintype.card_fin] at hc
  have hm : 1 ≤ G.m := by
    obtain ⟨x, -⟩ := hG.binary.1.2.2.1 _ hG.binary.1.1
    exact Nat.one_le_iff_ne_zero.2 fun h => (Fin.cast h x).elim0
  have hsing : (univ : Finset (Fin G.m)).image (fun x => ({x} : Finset (Fin G.m))) ⊆
      G.clusters.filter fun U => ¬ 2 ≤ #U := by
    intro U hU
    obtain ⟨x, -, rfl⟩ := mem_image.1 hU
    exact mem_filter.2 ⟨hG.binary.1.2.1 x, by simp⟩
  have hs := card_le_card hsing
  rw [card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin] at hs
  have := card_filter_add_card_filter_not (s := G.clusters) fun U => 2 ≤ #U
  unfold internal
  omega

omit [Fintype X] in
/-- **`SampleFull` terminates on tagged trees** and its trees are single-copy: every tree of `F` is the
tree on species of a set of genes in distinct species. -/
theorem sampleFull_spec (hG : G.IsTagged) {A : Finset (Fin G.m)} (hA : A.Nonempty)
    {t : Finset (Finset X)} (ht : t ∈ G.sampleFull A) :
    ∃ B ⊆ A, B.Nonempty ∧ #(G.species B) = #B ∧ t = G.speciesClusters B :=
  search_sampleFull_spec hG hA ht

omit [Fintype X] in
/-- **The size of `F`** (`alg2:F`). `SampleFull` produces at most one more tree than `G` has
duplication nodes. -/
theorem card_sampleFull_le (hG : G.IsTagged) : #(G.sampleFull univ) ≤ #G.dups + 1 := by
  have h := card_sampleFull_le_dupNodes hG _ univ rfl
  have := card_le_card (filter_subset_filter (fun U => G.spec U = false) (restrictNodes_subset univ))
  exact h.trans (Nat.add_le_add_right this 1)

omit [Fintype X] in
/-- A tree whose genes are in distinct species, such as a tree with no duplication and one gene in
each species: `F` is the tree itself. -/
theorem sampleFull_of_injective (hG : G.IsTagged) (hb : Function.Injective G.label) :
    G.sampleFull univ = {G.clusters.image G.species} := by
  have h1 : #(G.species univ) = #(univ : Finset (Fin G.m)) := card_image_of_injective _ hb
  rw [sampleFull.eq_1, ite_eq_left h1, speciesClusters,
    filter_true_of_mem fun C hC => by simpa using hG.binary.1.2.2.1 C hC]
  simp only [inter_univ]

end GeneTree

namespace GeneTree

variable {G : GeneTree X}

omit [Fintype X] in
/-- **The sample of each gene tree** (`alg2:I`, "Search Space": "per each gene, `2^C` (default:
`C = 4`) single-copy trees are sampled from `F`, creating a multiset `I`"). Whatever the random
choices, the multiset part of `SampleFull(G, A, c)` has `2^c` trees, each of them in the set part
`F`. -/
theorem sampleFullMulti_spec (hG : G.IsTagged) (pick : Finset (Fin G.m) → Bool)
    {A : Finset (Fin G.m)} (hA : A.Nonempty) (c : ℕ) :
    Multiset.card (G.sampleFullMulti pick A c) = 2 ^ c ∧
      ∀ t ∈ G.sampleFullMulti pick A c, t ∈ G.sampleFull A := by
  induction hn : #A using Nat.strong_induction_on generalizing A c with
  | _ n ih =>
    rw [sampleFullMulti.eq_1, sampleFull.eq_1]
    by_cases h1 : #(G.species A) = #A
    · simp only [h1, ite_true, Multiset.card_replicate, mem_singleton, true_and]
      exact fun t ht => Multiset.eq_of_mem_replicate ht
    -- `A_l` and `A_r` are nonempty and smaller than `A`
    obtain ⟨a, -, p, hp⟩ := exists_highestDup_of_card_ne hG h1
    obtain ⟨⟨b, hbA, hbl, hbp⟩, ⟨d, hdA, hdr, hdp⟩⟩ := parts_of_highestDup hG hp
    have hl : #(G.leftPart A) < #A := card_lt_card
      ⟨filter_subset _ _, fun h => notMem_leftPart_of hdp hdr (h hdA)⟩
    have hr : #(G.rightPart A) < #A := card_lt_card
      ⟨filter_subset _ _, fun h => notMem_rightPart_of hbp hbl (h hbA)⟩
    have hlne : (G.leftPart A).Nonempty := ⟨b, mem_leftPart_of hbA hbp hbl⟩
    have hrne : (G.rightPart A).Nonempty := ⟨d, mem_rightPart_of hdA hdp hdr⟩
    have ihl := fun c' => ih _ (hn ▸ hl) hlne c' rfl
    have ihr := fun c' => ih _ (hn ▸ hr) hrne c' rfl
    simp only [h1, ite_false, hl, hr, and_self, ite_true]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · -- `c = 0`: the multiset of one side, a single tree
      by_cases hpick : pick A = true
      · simp only [ite_true, hpick]
        exact ⟨(ihl 0).1, fun t ht => mem_union_left _ ((ihl 0).2 t ht)⟩
      · simp only [ite_true, hpick]
        exact ⟨(ihr 0).1, fun t ht => mem_union_right _ ((ihr 0).2 t ht)⟩
    · -- `c > 0`: both sides, `2^(c-1)` trees each
      simp only [hc.ne', ite_false, Multiset.card_add, (ihl (c - 1)).1, (ihr (c - 1)).1,
        Multiset.mem_add]
      refine ⟨by rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hc], fun t ht => ?_⟩
      rcases ht with ht | ht
      · exact mem_union_left _ ((ihl (c - 1)).2 t ht)
      · exact mem_union_right _ ((ihr (c - 1)).2 t ht)

end GeneTree

/-- **The size of `X`** (`alg2:poly`). The bipartitions of `X` beyond those of ASTRAL-III's methods
number at most `2n` per tree of `F`, so at most `2n` times the number of genes of all the gene trees. -/
theorem card_buildX_le {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (𝒳₃ : Finset (Finset (Finset X))) (complete : Finset (Finset X) → Finset (Finset X))
    (hc : ∀ t, IsBinaryHierarchy (complete t)) :
    #(buildX 𝒢 𝒳₃ complete) ≤ #𝒳₃ + 2 * Fintype.card X * ∑ i, (𝒢 i).m := by
  -- the bipartitions of a binary tree on `n` species are those of its `2n - 1` clusters
  have hT : ∀ t, #(((unroot (complete t)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty).image
      Astral.bipartition) ≤ 2 * Fintype.card X := by
    intro t
    calc _ ≤ #((complete t).image Astral.bipartition) := by
          refine card_le_card fun b hb => ?_
          obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
          rcases mem_unroot.1 (mem_filter.1 hA).1 with ⟨h, -⟩ | ⟨h, -⟩
          · exact mem_image_of_mem _ h
          · exact mem_image.2 ⟨Aᶜ, h, by rw [Astral.bipartition, Astral.bipartition, compl_compl,
              pair_comm]⟩
      _ ≤ #(complete t) := card_image_le
      _ = 2 * Fintype.card X - 1 := counts_card_eq (hc t)
      _ ≤ 2 * Fintype.card X := Nat.sub_le _ _
  -- `#F ≤ #dups + 1 ≤ m` for each gene tree
  have hF : ∀ i, #((𝒢 i).sampleFull univ) ≤ (𝒢 i).m := fun i =>
    (GeneTree.card_sampleFull_le (h𝒢 i)).trans
      ((Nat.add_le_add_right (card_le_card (filter_subset _ _)) 1).trans
        (GeneTree.search_card_internal_lt (h𝒢 i)))
  unfold buildX
  calc _ ≤ #𝒳₃ + #(univ.biUnion fun i => ((𝒢 i).sampleFull univ).biUnion fun t =>
          ((unroot (complete t)).filter fun A => A.Nonempty ∧ Aᶜ.Nonempty).image
            Astral.bipartition) := card_union_le _ _
    _ ≤ #𝒳₃ + ∑ i, ∑ _t ∈ (𝒢 i).sampleFull univ, 2 * Fintype.card X := by
      gcongr
      exact card_biUnion_le.trans (sum_le_sum fun i _ =>
        card_biUnion_le.trans (sum_le_sum fun t _ => hT t))
    _ ≤ #𝒳₃ + ∑ i, (𝒢 i).m * (2 * Fintype.card X) := by
      gcongr with i
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hF i)
    _ = #𝒳₃ + 2 * Fintype.card X * ∑ i, (𝒢 i).m := by
      rw [mul_sum]
      simp only [mul_comm]

end AstralPro
