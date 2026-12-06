module

public import AstralPro.Algorithm.SearchSpace
public import AstralPro.External.ZhangEtAl2018.PartitionBound
public import Astral.Approach.RunningTime

/-!
# Claim 3: the running time of ASTRAL-Pro

Zhang et al. 2020, Claim 3 and its sketch of proof: "the running time of ASTRAL-Pro is
`O(D|X|^1.73) = O(D(nN)^1.73)`, where `N = Σ_G |ℒ_G|` and `D` denotes the number of unique gene tree
tripartitions tagged as speciations". By counting each unique gene tree tripartition once against each
species tree tripartition, the dynamic program computes `w_pro` of each allowed tripartition with `D`
evaluations of `QI_pro` (`wPro_eq_sum_unique`); the allowed tripartitions are the triples
`(A₁, A₂, A)` of clusters of `X* ∪ {S}` with `A = A₁ ⊎ A₂`, at most `|X* ∪ {S}|^{3/p}` by Kane and
Tao's bound, as in ASTRAL-III's analysis (a hypothesis until lean4-astral-iii is published).

## Conventions

There is no machine model, as in ASTRAL's formalization: the count `proOperations` charges one
evaluation of `QI_pro` for each pair of an allowed tripartition and a unique speciation tripartition.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The tripartition `M_w = (α(w₁)|α(w₂)|M₃)` of a node `w` of `G`. -/
def GeneTree.tripartitionAt (G : GeneTree X) (w : Finset (Fin G.m)) : Finset X × Finset X × Finset X :=
  (G.species (G.left w), G.species (G.right w), G.outerSpecies w)

/-- The unique gene tree tripartitions tagged as speciations, over all the gene trees; `D` is their
number. -/
def speciationTripartitions {k : ℕ} (𝒢 : Fin k → GeneTree X) :
    Finset (Finset X × Finset X × Finset X) :=
  univ.biUnion fun i => ((𝒢 i).internal.filter fun w => (𝒢 i).spec w = true).image
    (𝒢 i).tripartitionAt

/-- The number of speciation nodes with the tripartition `M`. -/
def multiplicity {k : ℕ} (𝒢 : Fin k → GeneTree X) (M : Finset X × Finset X × Finset X) : ℕ :=
  ∑ i, #(((𝒢 i).internal.filter fun w => (𝒢 i).spec w = true).filter fun w =>
    (𝒢 i).tripartitionAt w = M)

omit [Fintype X] in
/-- **Counting each unique tripartition once** (`claim3:unique`). `w_pro(P)` is the sum over the unique
speciation tripartitions `M`, each with its number of nodes, of `QI_pro(P, M)`. -/
theorem wPro_eq_sum_unique {k : ℕ} (𝒢 : Fin k → GeneTree X) (P₁ P₂ P₃ : Finset X) :
    wPro 𝒢 P₁ P₂ P₃ = ∑ M ∈ speciationTripartitions 𝒢,
      (multiplicity 𝒢 M : ℝ) * qiPro P₁ P₂ P₃ M.1 M.2.1 M.2.2 := by
  unfold multiplicity
  simp_rw [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  unfold wPro
  refine sum_congr rfl fun i _ => ?_
  set S := (𝒢 i).internal.filter fun w => (𝒢 i).spec w = true
  have hmaps : ∀ w ∈ S, (𝒢 i).tripartitionAt w ∈ speciationTripartitions 𝒢 := fun w hw =>
    mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hw⟩
  -- the sum over the speciation nodes, grouped by their tripartition
  calc ∑ w ∈ (𝒢 i).internal, (𝒢 i).qiProNode P₁ P₂ P₃ w * (if (𝒢 i).spec w then 1 else 0)
      = ∑ w ∈ S, qiPro P₁ P₂ P₃ ((𝒢 i).tripartitionAt w).1 ((𝒢 i).tripartitionAt w).2.1
          ((𝒢 i).tripartitionAt w).2.2 := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        rfl
    _ = ∑ M ∈ speciationTripartitions 𝒢, ∑ w ∈ S with (𝒢 i).tripartitionAt w = M,
          qiPro P₁ P₂ P₃ ((𝒢 i).tripartitionAt w).1 ((𝒢 i).tripartitionAt w).2.1
            ((𝒢 i).tripartitionAt w).2.2 := (sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
        refine sum_congr rfl fun M _ => ?_
        rw [sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_const, nsmul_eq_mul]

/-- The operations of the dynamic program of ASTRAL-Pro with the allowed clusters `𝒞 = X*`: one
evaluation of `QI_pro` for each allowed tripartition and each unique speciation tripartition. -/
def proOperations {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒞 : Finset (Finset X)) : ℕ :=
  #(Astral.allowedTripartitions 𝒞) * #(speciationTripartitions 𝒢)

omit [Fintype X] in
/-- **`D = O(N)`** (`claim3:D`). There are at most as many unique speciation tripartitions as genes. -/
theorem card_speciationTripartitions_le {k : ℕ} (𝒢 : Fin k → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) : #(speciationTripartitions 𝒢) ≤ ∑ i, (𝒢 i).m :=
  card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans ((card_filter_le _ _).trans
    (Nat.le_of_succ_le (GeneTree.search_card_internal_lt (h𝒢 i)))))

/-- Kane and Tao's bound, assumed for the families of sets in one universe, holds for the families
of subsets of a finite type in any universe: relabelling the elements by `Fin n` changes neither the
number of sets nor the number of triples. -/
private theorem partitionBound_of_fintype.{u, v} (hKT : External.ZhangEtAl2018.PartitionBound.{v})
    {α : Type u} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    (#(External.ZhangEtAl2018.partitionTriples 𝒜) : ℝ) ≤
      (#𝒜 : ℝ) ^ (3 / External.ZhangEtAl2018.p) := by
  let e : α ≃ ULift.{v} (Fin (Fintype.card α)) := (Fintype.equivFin α).trans Equiv.ulift.symm
  let E := e.finsetCongr
  have hE : ∀ s t : Finset α, E s ∪ E t = E (s ∪ t) := fun s t => by
    simp only [E, Equiv.finsetCongr_apply, map_union]
  have hD : ∀ s t : Finset α, Disjoint (E s) (E t) ↔ Disjoint s t := fun s t => by
    simp only [E, Equiv.finsetCongr_apply, disjoint_map]
  have hcard : #(𝒜.map E.toEmbedding) = #𝒜 := card_map _
  have htri : #(External.ZhangEtAl2018.partitionTriples (𝒜.map E.toEmbedding)) =
      #(External.ZhangEtAl2018.partitionTriples 𝒜) := by
    refine (card_nbij' (fun t => (E.symm t.1, E.symm t.2.1, E.symm t.2.2))
      (fun t => (E t.1, E t.2.1, E t.2.2)) ?_ ?_ ?_ ?_)
    · intro t ht
      simp only [External.ZhangEtAl2018.partitionTriples, mem_coe, mem_filter, mem_product,
        mem_map_equiv] at ht ⊢
      obtain ⟨⟨h1, h2, h3⟩, hd, hu⟩ := ht
      refine ⟨⟨h1, h2, h3⟩, ?_, ?_⟩
      · rwa [← hD, E.apply_symm_apply, E.apply_symm_apply]
      · apply E.injective
        rw [← hE, E.apply_symm_apply, E.apply_symm_apply, E.apply_symm_apply, hu]
    · intro t ht
      simp only [External.ZhangEtAl2018.partitionTriples, mem_coe, mem_filter, mem_product,
        mem_map_equiv, E.symm_apply_apply] at ht ⊢
      obtain ⟨⟨h1, h2, h3⟩, hd, hu⟩ := ht
      exact ⟨⟨h1, h2, h3⟩, (hD _ _).2 hd, by rw [hE, hu]⟩
    · intro t _
      simp
    · intro t _
      simp
  have := hKT (ULift.{v} (Fin (Fintype.card α))) (𝒜.map E.toEmbedding)
  rwa [htri, hcard] at this

/-- **Claim 3** (`claim3`). Under Kane and Tao's bound, the dynamic program of ASTRAL-Pro with a set
`𝒳` of bipartitions takes at most `D · (2|X| + 1)^1.73` operations, `O(D|X|^1.73)`. -/
theorem claim3 (hKT : External.ZhangEtAl2018.PartitionBound) {k : ℕ} (𝒢 : Fin k → GeneTree X)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, Astral.IsBipartition b) :
    (proOperations 𝒢 (Astral.sides 𝒳) : ℝ) ≤
      #(speciationTripartitions 𝒢) * ((2 * #𝒳 + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) := by
  set 𝒞 := Astral.sides 𝒳
  -- the allowed tripartition `(A, A')` gives the triple `(A', A - A', A)` of clusters of `X* ∪ {S}`
  have hinj : #(Astral.allowedTripartitions 𝒞) ≤
      #(External.ZhangEtAl2018.partitionTriples (insert univ 𝒞)) := by
    refine card_le_card_of_injOn (fun q => (q.2, q.1 \ q.2, q.1)) (fun q hq => ?_)
      (fun q _ q' _ h => ?_)
    · obtain ⟨hmem, hss, hdiff⟩ := mem_filter.1 hq
      obtain ⟨h1, h2⟩ := mem_product.1 hmem
      simp only [External.ZhangEtAl2018.partitionTriples, mem_coe, mem_filter, mem_product]
      exact ⟨⟨mem_insert_of_mem h2, mem_insert_of_mem hdiff, h1⟩, disjoint_sdiff,
        union_sdiff_of_subset hss.subset⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.1
  -- `X*` has at most two sides per bipartition
  have hcard : #(insert univ 𝒞) ≤ 2 * #𝒳 + 1 := by
    have : #𝒞 ≤ 2 * #𝒳 := by
      calc #𝒞 ≤ ∑ b ∈ 𝒳, #(id b) := card_biUnion_le
        _ ≤ ∑ _b ∈ 𝒳, 2 := sum_le_sum fun b hb => by
            obtain ⟨A, -, -, rfl⟩ := h𝒳 b hb
            exact card_le_two
        _ = 2 * #𝒳 := by rw [sum_const, smul_eq_mul, mul_comm]
    exact (card_insert_le _ _).trans (by omega)
  have hone : (1 : ℝ) ≤ #(insert univ 𝒞) := by
    exact_mod_cast card_pos.2 (insert_nonempty _ _)
  have hbound : (#(Astral.allowedTripartitions 𝒞) : ℝ) ≤ ((2 * #𝒳 + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) :=
    calc (#(Astral.allowedTripartitions 𝒞) : ℝ)
        ≤ #(External.ZhangEtAl2018.partitionTriples (insert univ 𝒞)) := by exact_mod_cast hinj
      _ ≤ (#(insert univ 𝒞) : ℝ) ^ (3 / External.ZhangEtAl2018.p) :=
        partitionBound_of_fintype hKT _
      _ ≤ (#(insert univ 𝒞) : ℝ) ^ (1.73 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hone External.ZhangEtAl2018.three_div_p_lt.le
      _ ≤ ((2 * #𝒳 + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard) (by norm_num)
  rw [proOperations, Nat.cast_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

/-- **Claim 3 with Algorithm 2** (`claim3:poly`). With `X` built by Algorithm 2, of size
`O(nN)` when ASTRAL-III's methods give `O(nN)` bipartitions, the running time is `O(D(nN)^1.73)`,
and with `D ≤ N` (`card_speciationTripartitions_le`) polynomial in the number of species and of
genes. -/
theorem claim3_buildX (hKT : External.ZhangEtAl2018.PartitionBound) {k : ℕ}
    (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged) (𝒳₃ : Finset (Finset (Finset X)))
    (h𝒳₃ : ∀ b ∈ 𝒳₃, Astral.IsBipartition b) (complete : Finset (Finset X) → Finset (Finset X))
    (hc : ∀ t, IsBinaryHierarchy (complete t)) :
    (proOperations 𝒢 (Astral.sides (buildX 𝒢 𝒳₃ complete)) : ℝ) ≤
      #(speciationTripartitions 𝒢) *
        ((2 * (#𝒳₃ + 2 * Fintype.card X * ∑ i, (𝒢 i).m) + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) := by
  have h𝒳 : ∀ b ∈ buildX 𝒢 𝒳₃ complete, Astral.IsBipartition b := by
    intro b hb
    rcases mem_union.1 hb with hb | hb
    · exact h𝒳₃ b hb
    · obtain ⟨i, -, hb⟩ := mem_biUnion.1 hb
      obtain ⟨t, -, hb⟩ := mem_biUnion.1 hb
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
      obtain ⟨-, hA₁, hA₂⟩ := mem_filter.1 hA
      exact ⟨A, hA₁, hA₂, rfl⟩
  have hX := card_buildX_le 𝒢 h𝒢 𝒳₃ complete hc
  calc (proOperations 𝒢 (Astral.sides (buildX 𝒢 𝒳₃ complete)) : ℝ)
      ≤ #(speciationTripartitions 𝒢) * ((2 * #(buildX 𝒢 𝒳₃ complete) + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) :=
        claim3 hKT 𝒢 h𝒳
    _ ≤ #(speciationTripartitions 𝒢) *
        ((2 * (#𝒳₃ + 2 * Fintype.card X * ∑ i, (𝒢 i).m) + 1 : ℕ) : ℝ) ^ (1.73 : ℝ) := by
        gcongr

end AstralPro
