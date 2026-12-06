module

public import AstralPro.Algorithm.Claim2
public import AstralPro.Hardness.PolyTime
public import AstralPro.External.LafondScornavacca2019.NPHard
public import Phylogenetics.Hierarchy.Counts

/-!
# The MLQST problem is NP-hard

Zhang et al. 2020, "Statistical Consistency": "When the input set `𝒢` has only speciation nodes, the
MLQST problem reduces to the MQSST problem solved by ASTRAL. Thus, like the MQSST, the MLQST is
NP-hard (Lafond and Scornavacca 2019)."

The decision version, on instances given as data: the number `n` of species `0, …, n - 1`, the gene
trees, each the species of its genes, its clusters tagged as speciations and its clusters tagged as
duplications (each a list of genes), and a threshold. The clusters of a gene tree are the listed ones,
all its genes and the single genes. An instance belongs to the problem when its gene trees are tagged
trees (Definition 1) and some binary tree on the species has per-locus quartet score at least the
threshold (`mlqst`). Instances are encoded in binary (`encMLQST`). Polynomial time is that of
multi-tape Turing machines, and NP-hardness that of the CSLib frontier library, as for MQSST in
ASTRAL's formalization.

The reduction follows the paper. An instance of MQSST whose gene trees are binary unrooted trees
becomes an instance of MLQST: each gene tree is rooted on the pendant edge of the species `0`, with
one gene in each species and every internal node a speciation (`hard_conv`). The rooting of a binary
unrooted tree at a taxon is a rooted binary tree with the same unrooted tree, and on such gene trees
the per-locus score of a binary tree is ASTRAL's score (Claim 2, `plScore_eq_score`), so the two
instances belong to their problems together. MQSST is NP-hard on such instances, with the number
of species in unary (`External.LafondScornavacca2019.mqsst_npHard_binary`, Lafond and Scornavacca's
theorem, which they state for binary input trees, by their reduction from Cyclic Ordering). The
rooted gene trees list their genes, one for each species, so the reduction reads the number of
species in unary, as Lafond and Scornavacca's construction writes it.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics Cslib Cslib.Complexity Turing.MultiTapeTM

/-- A gene tree of an instance: the species of its genes, its clusters tagged as speciations, its
clusters tagged as duplications. -/
abbrev GeneTreeData := List ℕ × List (List ℕ) × List (List ℕ)

/-- An instance of the decision version of MLQST: the number of species, the gene trees, the
threshold. -/
abbrev MLQSTInstance := ℕ × List GeneTreeData × ℕ

/-- The encoding of an instance, in binary. -/
def encMLQST : MLQSTInstance ↪ List Bool :=
  encProd encNat (encProd (encList (encProd (encList encNat)
    (encProd (encList (encList encNat)) (encList (encList encNat))))) encNat)

/-- The gene tree `G` on the species `Fin n` is the one that the data `g` describe: its genes have the
listed species, its clusters are the listed ones with all the genes and the single genes, and its
internal nodes tagged as speciations are the clusters listed as such. -/
def Encodes (n : ℕ) (g : GeneTreeData) (G : GeneTree (Fin n)) : Prop :=
  G.m = g.1.length ∧ (∀ j : Fin G.m, ((G.label j : Fin n) : ℕ) = g.1.getD j 0) ∧
    G.clusters = insert univ ((univ.image fun j => {j}) ∪
      ((g.2.1 ++ g.2.2).map fun c => univ.filter fun j : Fin G.m => (j : ℕ) ∈ c).toFinset) ∧
    ∀ U ∈ G.internal, G.spec U = true ↔ ∃ c ∈ g.2.1, U = univ.filter fun j : Fin G.m => (j : ℕ) ∈ c

/-- **MLQST, the decision version**: the gene trees of the instance are tagged trees, and some binary
tree on the species has per-locus quartet score at least the threshold. -/
def mlqst : Set MLQSTInstance :=
  {x | ∃ 𝒢 : Fin x.2.1.length → GeneTree (Fin x.1),
    (∀ i, (𝒢 i).IsTagged ∧ Encodes x.1 x.2.1[(i : ℕ)] (𝒢 i)) ∧
      ∃ T : Finset (Finset (Fin x.1)), IsBinaryTree T ∧ x.2.2 ≤ plScore 𝒢 T}

/-! ### The rooting of a binary unrooted tree on the pendant edge of a species -/

section Rooting

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The rooting at the taxon `r` is the rooting on the pendant edge of `r`. -/
private theorem hard_rootedAt_eq {T : Finset (Finset X)} (hT : IsSplitFamily T) (r : X) :
    rootedAt T r = counts_reroot T {r} := by
  ext C
  rw [mem_rootedAt, counts_mem_reroot]
  constructor
  · rintro (h | rfl | ⟨hC, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hT.singleton_mem r, Or.inl subset_rfl⟩
    · exact Or.inr ⟨hC, Or.inr fun x hx => mem_compl.2 fun h => hr (mem_singleton.1 h ▸ hx)⟩
  · rintro (h | ⟨hC, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((subset_singleton_iff.1 h).resolve_left (hT.nonempty C hC).ne_empty))
    · exact Or.inr (Or.inr ⟨hC, fun hr => mem_compl.1 (h hr) (mem_singleton_self r)⟩)

/-- The rooting of a binary unrooted tree at a taxon is a rooted binary tree. -/
private theorem hard_isBinaryHierarchy_rootedAt {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (r : X) : IsBinaryHierarchy (rootedAt T r) := by
  obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
  have hS : IsSplitFamily (unroot H) := isSplitFamily_unroot hH.1 hX
  rw [hard_rootedAt_eq hS]
  exact (counts_reroot_spec hH hX (hS.singleton_mem r)).1

end Rooting

/-! ### The rooted gene trees of an instance of MQSST -/

open Astral

/-- The clusters that the data `hard_rootData n t` describe, with all the species and the single
species. -/
private def hard_clusters (n : ℕ) (t : List (List ℕ)) : Finset (Finset (Fin n)) :=
  insert univ ((univ.image fun j => {j}) ∪ (((hard_rootData n t).2.1 ++ (hard_rootData n t).2.2).map
    fun c => univ.filter fun j : Fin n => (j : ℕ) ∈ c).toFinset)

/-- The clusters of the data of the rooted gene tree are those of the rooting of the unrooted gene
tree at the species `0`. -/
private theorem hard_clusters_eq {n : ℕ} (hn : 2 ≤ n) {t : List (List ℕ)}
    (hT : IsUnrootedTree (treeOf n t)) :
    hard_clusters n t = rootedAt (treeOf n t) ⟨0, by omega⟩ := by
  have hS := hT.isSplitFamily (by simpa using hn)
  have hrange : (univ.filter fun j : Fin n => (j : ℕ) ∈ List.range n) = univ := by
    ext j
    simp
  ext C
  simp only [hard_clusters, hard_rootData, mem_insert, mem_union, mem_image, mem_univ, true_and,
    List.mem_toFinset, List.mem_map, List.append_nil, List.mem_append, List.mem_filter,
    List.mem_singleton, mem_rootedAt]
  constructor
  · rintro (rfl | ⟨j, rfl⟩ | ⟨c, (⟨hc, h0⟩ | rfl), rfl⟩)
    · exact Or.inl rfl
    · by_cases hj : j = ⟨0, by omega⟩
      · exact Or.inr (Or.inl (by rw [hj]))
      · exact Or.inr (Or.inr ⟨hS.singleton_mem j, by simpa [eq_comm] using hj⟩)
    · refine Or.inr (Or.inr ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨c, hc, rfl⟩), ?_⟩)
      simpa using h0
    · exact Or.inl hrange
  · rintro (rfl | rfl | ⟨hC, h0⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
      refine Or.inr (Or.inr ⟨A, Or.inl ⟨hA, ?_⟩, rfl⟩)
      simpa [sideOf] using h0

/-- A cluster of the data with two species or more is listed among the clusters tagged as
speciations. -/
private theorem hard_listed {n : ℕ} {t : List (List ℕ)} {U : Finset (Fin n)}
    (hU : U ∈ hard_clusters n t) (h2 : 2 ≤ #U) :
    ∃ c ∈ (hard_rootData n t).2.1, U = univ.filter fun j : Fin n => (j : ℕ) ∈ c := by
  simp only [hard_clusters, mem_insert, mem_union, mem_image, mem_univ, true_and,
    List.mem_toFinset, List.mem_map] at hU
  rcases hU with rfl | ⟨j, rfl⟩ | ⟨c, hc, rfl⟩
  · refine ⟨List.range n, by simp [hard_rootData], ?_⟩
    ext j
    simp
  · simp at h2
  · exact ⟨c, by simpa [hard_rootData] using hc, rfl⟩

/-- A child chosen at each node, when it has one. -/
private def hard_left {n : ℕ} (H : Finset (Finset (Fin n))) (U : Finset (Fin n)) : Finset (Fin n) :=
  if h : (childClusters H U).Nonempty then Classical.choose h else U

/-- The rooted gene tree of the unrooted gene tree `t` on the species `0, …, n - 1`: one gene in each
species, rooted on the pendant edge of the species `0`, every internal node a speciation. -/
private def hard_rooted (n : ℕ) (t : List (List ℕ)) : GeneTree (Fin n) where
  m := n
  clusters := hard_clusters n t
  label := id
  left := hard_left (hard_clusters n t)
  spec := fun _ => true

/-- The rooted gene tree of a binary unrooted gene tree is a tagged tree that the data
`hard_rootData n t` describe. -/
private theorem hard_rooted_spec {n : ℕ} (hn : 2 ≤ n) {t : List (List ℕ)}
    (hT : IsBinaryTree (treeOf n t)) :
    (hard_rooted n t).IsTagged ∧ Encodes n (hard_rootData n t) (hard_rooted n t) := by
  have hbin : IsBinaryHierarchy (hard_clusters n t) := by
    rw [hard_clusters_eq hn hT.isUnrootedTree]
    exact hard_isBinaryHierarchy_rootedAt hT (by simpa using hn) _
  have hleft : ∀ U ∈ hard_clusters n t, 2 ≤ #U →
      hard_left (hard_clusters n t) U ∈ childClusters (hard_clusters n t) U := by
    intro U hU h2
    have hc := (isBinaryHierarchy_iff_card_childClusters.1 hbin).2 U hU h2
    have hne : (childClusters (hard_clusters n t) U).Nonempty := card_pos.1 (by omega)
    unfold hard_left
    split
    · exact Classical.choose_spec ‹_›
    · exact absurd hne ‹_›
  have hdisj : ∀ U : Finset (Fin n),
      Disjoint ((hard_left (hard_clusters n t) U).image id)
        ((U \ hard_left (hard_clusters n t) U).image id) := fun U => by
    simp only [image_id]
    exact disjoint_sdiff
  have hlabel : ∀ j : Fin n, (j : ℕ) = (List.range n).getD j 0 := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range j.isLt]
    rfl
  refine ⟨⟨hbin, hleft, fun U _ _ _ => hdisj U⟩, ?_, hlabel, rfl, fun U hU => ?_⟩
  · simp [hard_rooted, hard_rootData]
  · exact iff_of_true rfl (hard_listed (mem_filter.1 hU).1 (mem_filter.1 hU).2)

/-- A gene tree that the data `hard_rootData n t` describe has only speciations and one gene in each
species, and its unrooted tree on species is the unrooted gene tree `t`. -/
private theorem hard_of_encodes {n : ℕ} (hn : 2 ≤ n) {t : List (List ℕ)}
    (hT : IsUnrootedTree (treeOf n t)) {G : GeneTree (Fin n)}
    (hG : Encodes n (hard_rootData n t) G) :
    G.OnlySpeciations ∧ Function.Bijective G.label ∧ G.speciesTree = treeOf n t := by
  obtain ⟨m, clusters, label, left, spec⟩ := G
  obtain ⟨hm, hlab, hcl, hspec⟩ := hG
  simp only [hard_rootData, List.length_range] at hm
  subst hm
  have hlabel : label = id := funext fun j => Fin.ext (by
    simpa [hard_rootData, List.getD_eq_getElem?_getD, List.getElem?_range, j.isLt] using hlab j)
  subst hlabel
  change clusters = hard_clusters m t at hcl
  subst hcl
  refine ⟨fun U hU => (hspec U hU).2 ?_, Function.bijective_id, ?_⟩
  · simpa using hard_listed (mem_filter.1 hU).1 (mem_filter.1 hU).2
  · have hS := hT.isSplitFamily (by simpa using hn)
    change unroot ((hard_clusters m t).image fun A => A.image id) = _
    simp only [image_id, image_id']
    rw [hard_clusters_eq hn hT, unroot_rootedAt hS]

/-- **The per-locus score is ASTRAL's score** on the rooted gene trees of binary unrooted gene trees,
by Claim 2. -/
private theorem hard_score_eq {n : ℕ} {ts : List (List (List ℕ))}
    (hts : ∀ t ∈ ts, 2 ≤ n ∧ IsBinaryTree (treeOf n t)) (k : ℕ)
    (𝒢 : Fin (ts.map (hard_rootData n)).length → GeneTree (Fin n))
    (h𝒢 : ∀ i, (𝒢 i).IsTagged ∧ Encodes n (ts.map (hard_rootData n))[(i : ℕ)] (𝒢 i))
    {T : Finset (Finset (Fin n))} (hT : IsBinaryTree T) :
    (plScore 𝒢 T : ℝ) = score (geneTreesOf ((n, ts, k) : MQSSTInstance)) T := by
  have hlen : (ts.map (hard_rootData n)).length = ts.length := List.length_map _
  have hi : ∀ i : Fin (ts.map (hard_rootData n)).length,
      2 ≤ n ∧ IsBinaryTree (treeOf n ts[(i : ℕ)]) ∧
        Encodes n (hard_rootData n ts[(i : ℕ)]) (𝒢 i) := fun i => by
    have hmem : ts[(i : ℕ)]'(hlen ▸ i.2) ∈ ts := List.getElem_mem _
    have h := (h𝒢 i).2
    rw [List.getElem_map] at h
    exact ⟨(hts _ hmem).1, (hts _ hmem).2, h⟩
  have hG := fun i => hard_of_encodes (hi i).1 (hi i).2.1.isUnrootedTree (hi i).2.2
  rw [plScore_eq_score 𝒢 (fun i => (h𝒢 i).1) (fun i => (hG i).1) (fun i => (hG i).2.1.2) hT]
  have : (fun i => (𝒢 i).speciesTree) =
      geneTreesOf ((n, ts, k) : MQSSTInstance) ∘ finCongr hlen := by
    funext i
    rw [(hG i).2.2]
    rfl
  rw [this, score_comp_equiv]

/-- **The reduction** on instances whose gene trees are binary trees on at least two species: the
instance of MQSST belongs to the problem exactly when the instance of MLQST with the gene trees
rooted on the pendant edge of the species `0`, every node a speciation, does. -/
private theorem hard_mem_iff (x : MQSSTInstance)
    (hx : ∀ t ∈ x.2.1, 2 ≤ x.1 ∧ IsBinaryTree (treeOf x.1 t)) :
    x ∈ mqsst ↔ hard_conv x ∈ mlqst := by
  obtain ⟨n, ts, k⟩ := x
  have hlen : (ts.map (hard_rootData n)).length = ts.length := List.length_map _
  constructor
  · rintro ⟨-, T, hT, -, hs⟩
    have hts : ∀ i : Fin (ts.map (hard_rootData n)).length,
        2 ≤ n ∧ IsBinaryTree (treeOf n (ts[(i : ℕ)]'(hlen ▸ i.2))) := fun i =>
      hx _ (List.getElem_mem _)
    let 𝒢 : Fin (ts.map (hard_rootData n)).length → GeneTree (Fin n) := fun i =>
      hard_rooted n (ts[(i : ℕ)]'(hlen ▸ i.2))
    have h𝒢 : ∀ i, (𝒢 i).IsTagged ∧ Encodes n (ts.map (hard_rootData n))[(i : ℕ)] (𝒢 i) := by
      intro i
      rw [List.getElem_map]
      exact hard_rooted_spec (hts i).1 (hts i).2
    refine ⟨𝒢, h𝒢, T, hT, ?_⟩
    have := hard_score_eq hx k 𝒢 h𝒢 hT
    exact_mod_cast hs.trans this.symm.le
  · rintro ⟨𝒢, h𝒢, T, hT, hs⟩
    refine ⟨fun t ht => (hx t ht).2.isUnrootedTree, T, hT,
      drawsFrom_allBipartitions hT.isUnrootedTree, ?_⟩
    rw [← hard_score_eq hx k 𝒢 h𝒢 hT]
    exact_mod_cast hs

/-- **MLQST is NP-hard** (`sc:nphard`). The decision version of MLQST, with polynomial-time reductions
on multi-tape Turing machines.

Proof: MLQST on gene trees with only speciation nodes and one gene in each species is MQSST (Claim
2, `plScore_eq_score`), which is NP-hard on binary gene trees, as Lafond and Scornavacca state it
(`External.LafondScornavacca2019.mqsst_npHard_binary`). An instance of MQSST with binary gene trees
becomes one of MLQST by rooting each unrooted gene tree on the pendant edge of the species `0` and
tagging every node as a speciation, with one gene in each species (`hard_conv`). The gene trees of
MLQST are rooted binary trees (Definition 1), and `mqsst` also accepts gene trees that are not
binary, so the reduction starts from Lafond and Scornavacca's instances, whose gene trees are
binary; it reads their number of species in unary, since the rooted gene trees list one gene for
each species. -/
theorem mlqst_npHard : NPHard encMLQST mlqst := by
  obtain ⟨α, encA, A, hA, f, hf, hiff, hbin⟩ := External.LafondScornavacca2019.mqsst_npHard_binary
  exact hA.trans ⟨fun a => hard_conv (f a), hard_computableInPolyTime_conv.comp hf,
    fun a => (hiff a).trans (hard_mem_iff (f a) (hbin a))⟩

end AstralPro
