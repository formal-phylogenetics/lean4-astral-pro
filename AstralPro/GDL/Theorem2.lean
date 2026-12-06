module

public import AstralPro.GDL.Law
public import AstralPro.GDL.Prop3
public import AstralPro.GDL.Quiet
public import AstralPro.Algorithm.SearchSpace
public import AstralPro.Algorithm.Claim2
public import AstralPro.Rooting.Claim1
public import Astral.Approach.Theorem2

/-!
# Theorem 2: statistical consistency under GDL

Zhang et al. 2020, "Statistical Consistency", Theorem 2: the solution of the MLQST problem is a statistically consistent
estimator of the species tree for correctly rooted and tagged gene trees; also with the search space
of Algorithm 2 ("restricting to `X` does not impact statistical consistency") and with partially
correct rootings ("Results", with Claim 1).

## Proof

By Proposition 3, every SQ of every observed gene tree matches the species tree, so on every
observed gene tree the unrooted species tree has the largest per-locus score
(`GDLModel.plScore_le`). With probability tending to `1`, one of the gene families has the history
with no event (`GDLModel.quiet`): the families are independent and that history has positive
probability. Its gene tree has one gene in each species, only speciations and the topology of the
species tree (`AstralPro.GDL.Quiet`), so its per-locus score of a binary tree counts the quartet
trees that the tree shares with the species tree (Claim 2), and the species tree scores strictly
more than every other binary tree. The unrooted species tree is then the only optimum of the sum
(`theorem2`).

On that event, ASTRAL-Pro returns the species tree (Theorem 1, `theorem2_returns`). When moreover
some family has no event, the search space of Algorithm 2 holds the bipartitions of the species
tree, and ASTRAL-Pro restricted to it returns the species tree (`theorem2_buildX`). Rerooting under
the condition of Claim 1 keeps every per-locus score, so the same event gives the result for
partially correct rootings (`theorem2_partial_root`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology
open AstralProChallenge (IsGDLSample)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The histories form a countable set -/

/-- A code of a history by a natural number. -/
private def thm2_encode : History → ℕ
  | .loss => 0
  | .leaf => 1
  | .dup h₁ h₂ => 2 * Nat.pair (thm2_encode h₁) (thm2_encode h₂) + 2
  | .spec h₁ h₂ => 2 * Nat.pair (thm2_encode h₁) (thm2_encode h₂) + 3

private theorem thm2_encode_injective : Function.Injective thm2_encode := by
  intro a
  induction a with
  | loss => intro b hb; cases b <;> simp only [thm2_encode] at hb ⊢ <;> omega
  | leaf => intro b hb; cases b <;> simp only [thm2_encode] at hb ⊢ <;> omega
  | dup a₁ a₂ ih₁ ih₂ =>
    intro b hb
    cases b with
    | dup b₁ b₂ =>
      simp only [thm2_encode] at hb
      have hp : Nat.pair (thm2_encode a₁) (thm2_encode a₂) =
          Nat.pair (thm2_encode b₁) (thm2_encode b₂) := by omega
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 hp
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [thm2_encode] at hb; omega
  | spec a₁ a₂ ih₁ ih₂ =>
    intro b hb
    cases b with
    | spec b₁ b₂ =>
      simp only [thm2_encode] at hb
      have hp : Nat.pair (thm2_encode a₁) (thm2_encode a₂) =
          Nat.pair (thm2_encode b₁) (thm2_encode b₂) := by omega
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 hp
      rw [ih₁ h₁, ih₂ h₂]
    | _ => simp only [thm2_encode] at hb; omega

private theorem thm2_countable : Countable History := thm2_encode_injective.countable

/-! ### The family with no event -/

/-- The unrooted species tree is a binary tree. -/
private theorem thm2_isBinaryTree (M : GDLModel X) : IsBinaryTree (unroot M.σ.clusters) :=
  isBinaryTree_iff.2
    ⟨M.σ.clusters, ⟨⟨M.σ.univ_mem, M.σ.singleton_mem, M.σ.nonempty_of_mem, M.σ.laminar⟩, M.binary⟩,
      rfl⟩

/-- **The history with no event has positive probability**, conditioned on survival. -/
private theorem thm2_condLaw_quiet_pos (M : GDLModel X) : 0 < M.condLaw (M.quiet univ) := by
  unfold AstralProChallenge.GDLModel.condLaw
  rw [ite_eq_left M.thm2_survives_quiet]
  exact div_pos (by rw [M.law_quiet]; exact Real.exp_pos _) M.survival_pos

/-- **On the gene tree with no event, the species tree is the only optimum.** That gene tree has one
gene in each species and only speciations, so its per-locus score of a binary tree is the number of
quartet trees that the tree shares with the gene tree on species (Claim 2), which is the unrooted
species tree; a binary tree other than the species tree misses one of its quartet trees. -/
private theorem thm2_plScore_lt_quiet (M : GDLModel X) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hne : T ≠ unroot M.σ.clusters) :
    (M.obs (M.quiet univ)).plScore T < (M.obs (M.quiet univ)).plScore (unroot M.σ.clusters) := by
  have hcond : M.condLaw (M.quiet univ) ≠ 0 := (thm2_condLaw_quiet_pos M).ne'
  have hG : (M.obs (M.quiet univ)).IsTagged := (M.prop3 hcond).1
  have hS : (M.obs (M.quiet univ)).OnlySpeciations := M.thm2_spec_quiet
  have hb : Function.Bijective (M.obs (M.quiet univ)).label := M.thm2_bijective_label_quiet
  have hst : (M.obs (M.quiet univ)).speciesTree = unroot M.σ.clusters := by
    unfold GeneTree.speciesTree
    rw [M.thm2_image_species_quiet]
  have hTs := thm2_isBinaryTree M
  -- the per-locus score of a binary tree is its quartet score against the species tree
  have hsc : ∀ T', IsBinaryTree T' → ((M.obs (M.quiet univ)).plScore T' : ℝ) =
      Astral.score (fun _ : Fin 1 => unroot M.σ.clusters) T' := by
    intro T' hT'
    have h := plScore_eq_score (fun _ : Fin 1 => M.obs (M.quiet univ)) (fun _ => hG) (fun _ => hS)
      (fun _ => hb.2) hT'
    simp only [plScore, univ_unique, sum_singleton, hst] at h
    exact h
  -- each quartet tree of the species tree has weight `1`, its alternatives weight `0`
  have hm : ∀ s r : QuartetTree X, Displays (unroot M.σ.clusters) s → r ∈ s.alternatives →
      Astral.geneWeight (fun _ : Fin 1 => unroot M.σ.clusters) r <
        Astral.geneWeight (fun _ : Fin 1 => unroot M.σ.clusters) s := by
    intro s r hs hr
    obtain ⟨hrt, hrs⟩ := QuartetTree.mem_alternatives.1 hr
    have hnr : ¬ Displays (unroot M.σ.clusters) r := fun hdr =>
      hrs (hTs.isUnrootedTree.displays_unique hdr hs hrt)
    simp [Astral.geneWeight, quartetCount, hs, hnr]
  have hlt := Astral.score_lt_of_margin hTs hm hT hne
  rw [← hsc T hT, ← hsc _ hTs] at hlt
  exact_mod_cast hlt

/-! ### The unique optimum -/

/-- The unrooted species tree is the unique optimum of the per-locus score on `𝒢`: it scores at
least as much as every tree, and strictly more than every other binary tree. -/
private def thm2_UniqueMax (M : GDLModel X) {k : ℕ} (𝒢 : Fin k → GeneTree X) : Prop :=
  (∀ T, plScore 𝒢 T ≤ plScore 𝒢 (unroot M.σ.clusters)) ∧
    ∀ T, IsBinaryTree T → T ≠ unroot M.σ.clusters → plScore 𝒢 T < plScore 𝒢 (unroot M.σ.clusters)

/-- **The unique optimum from one family with no event.** If every family has positive probability
and one of them has no event, the species tree scores at least as much as every tree on each of them
(Proposition 3), and strictly more than every other binary tree on the one with no event. -/
private theorem thm2_uniqueMax (M : GDLModel X) {k : ℕ} {h : Fin k → History}
    (hpos : ∀ i, M.condLaw (h i) ≠ 0) {i₀ : Fin k} (hi₀ : h i₀ = M.quiet univ) :
    thm2_UniqueMax M fun i => M.obs (h i) := by
  have hle : ∀ T, ∀ i ∈ (univ : Finset (Fin k)),
      (M.obs (h i)).plScore T ≤ (M.obs (h i)).plScore (unroot M.σ.clusters) :=
    fun T i _ => M.plScore_le (hpos i) T
  refine ⟨fun T => sum_le_sum (hle T), fun T hT hne => sum_lt_sum (hle T) ⟨i₀, mem_univ _, ?_⟩⟩
  show (M.obs (h i₀)).plScore T < (M.obs (h i₀)).plScore (unroot M.σ.clusters)
  rw [hi₀]
  exact thm2_plScore_lt_quiet M hT hne

/-- With a unique optimum, the optimal solutions of the MLQST problem are the unrooted species
tree. -/
private theorem thm2_isMLQSTOptimal_iff (M : GDLModel X) {k : ℕ} {𝒢 : Fin k → GeneTree X}
    (hu : thm2_UniqueMax M 𝒢) (T : Finset (Finset X)) :
    IsMLQSTOptimal 𝒢 T ↔ T = unroot M.σ.clusters := by
  constructor
  · intro hT
    by_contra hne
    have := hu.2 T hT.isBinaryTree hne
    have := hT.le _ (thm2_isBinaryTree M)
    omega
  · rintro rfl
    exact ⟨thm2_isBinaryTree M, fun T' _ => hu.1 T'⟩

/-- When the unrooted species tree is the only optimal solution of the MLQST problem, ASTRAL-Pro
with all bipartitions returns it: by Theorem 1, it returns a tree, and every tree it returns is
optimal. -/
private theorem thm2_returns_of (M : GDLModel X) {k : ℕ} {𝒢 : Fin k → GeneTree X}
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) (hopt : ∀ T, IsMLQSTOptimal 𝒢 T ↔ T = unroot M.σ.clusters) :
    ProReturns 𝒢 Astral.allBipartitions (unroot M.σ.clusters) := by
  have : Nonempty X := by
    obtain ⟨x, -⟩ := M.σ.nonempty_of_mem univ M.σ.univ_mem
    exact ⟨x⟩
  obtain ⟨hex, h1⟩ := theorem1 𝒢 h𝒢
  exact ⟨hex, fun T hT => (hopt T).1 (h1 T hT)⟩

/-- The optimal solutions of the MLQST problem depend only on the per-locus scores. -/
private theorem thm2_isMLQSTOptimal_congr {k : ℕ} {𝒢 𝒢' : Fin k → GeneTree X}
    (h : ∀ T, plScore 𝒢' T = plScore 𝒢 T) (T : Finset (Finset X)) :
    IsMLQSTOptimal 𝒢' T ↔ IsMLQSTOptimal 𝒢 T :=
  ⟨fun ⟨hb, hle⟩ => ⟨hb, fun T' hT' => by rw [← h, ← h]; exact hle T' hT'⟩,
    fun ⟨hb, hle⟩ => ⟨hb, fun T' hT' => by rw [h, h]; exact hle T' hT'⟩⟩

/-- A squeeze: if `a k ≤ c k + b k` and `c k ≤ 1`, with `a → 1` and `b → 0`, then `c → 1`. -/
private theorem thm2_tendsto_one {a b c : ℕ → ENNReal} (ha : Tendsto a atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ k, a k ≤ c k + b k) (hc : ∀ k, c k ≤ 1) :
    Tendsto c atTop (𝓝 1) := by
  have h := ENNReal.Tendsto.sub ha hb (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun k => tsub_le_iff_right.2 (hle k)) hc

/-! ### Probabilities -/

section Probability

variable {M : GDLModel X} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℕ → Ω → History}

/-- **Independence**: the probability that the families `t` have the history `q` and the families
`s` do not is `p^|t| (1 - p)^|s|`, with `p` the probability of `q`. -/
private theorem thm2_real_inter (hH : IsGDLSample M P H) (q : History) (s : Finset ℕ) :
    ∀ t : Finset ℕ, Disjoint s t →
      P.real ((⋂ j ∈ t, H j ⁻¹' {q}) ∩ ⋂ i ∈ s, (H i ⁻¹' {q})ᶜ) =
        M.condLaw q ^ #t * (1 - M.condLaw q) ^ #s := by
  induction s using Finset.induction_on with
  | empty =>
    intro t _
    simp only [notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ, card_empty,
      pow_zero, mul_one]
    have hl : ∀ i, (P (H i ⁻¹' {q})).toReal = M.condLaw q := fun i => hH.law i q
    rw [Measure.real, hH.indep t (fun _ => q), ENNReal.toReal_prod]
    simp only [hl, prod_const]
  | insert a s ha ih =>
    intro t hst
    have hat : a ∉ t := disjoint_left.1 hst (mem_insert_self a s)
    have hst' : Disjoint s t := disjoint_of_subset_left (subset_insert a s) hst
    have hst'' : Disjoint s (insert a t) := disjoint_insert_right.2 ⟨ha, hst'⟩
    have h1 := measureReal_inter_add_sdiff (μ := P)
      (s := (⋂ j ∈ t, H j ⁻¹' {q}) ∩ ⋂ i ∈ s, (H i ⁻¹' {q})ᶜ) (hH.measurable a q)
    have e1 : ((⋂ j ∈ t, H j ⁻¹' {q}) ∩ ⋂ i ∈ s, (H i ⁻¹' {q})ᶜ) ∩ H a ⁻¹' {q} =
        (⋂ j ∈ insert a t, H j ⁻¹' {q}) ∩ ⋂ i ∈ s, (H i ⁻¹' {q})ᶜ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_compl_iff, mem_insert, forall_eq_or_imp]
      tauto
    have e2 : ((⋂ j ∈ t, H j ⁻¹' {q}) ∩ ⋂ i ∈ s, (H i ⁻¹' {q})ᶜ) \ H a ⁻¹' {q} =
        (⋂ j ∈ t, H j ⁻¹' {q}) ∩ ⋂ i ∈ insert a s, (H i ⁻¹' {q})ᶜ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_compl_iff, mem_insert, forall_eq_or_imp]
      tauto
    rw [e1, ih _ hst'', e2, ih t hst', card_insert_of_notMem hat] at h1
    rw [card_insert_of_notMem ha]
    linear_combination h1

/-- The probability that none of the first `k` families has the history with no event is
`(1 - p)^k`. -/
private theorem thm2_real_none (hH : IsGDLSample M P H) (k : ℕ) :
    P.real (⋂ i ∈ range k, (H i ⁻¹' {M.quiet univ})ᶜ) = (1 - M.condLaw (M.quiet univ)) ^ k := by
  have := thm2_real_inter hH (M.quiet univ) (range k) ∅ (disjoint_empty_right _)
  simpa using this

/-- `(1 - p)^k` tends to `0`, since `0 < p`. -/
private theorem thm2_tendsto_pow (hH : IsGDLSample M P H) :
    Tendsto (fun k => (1 - M.condLaw (M.quiet univ)) ^ k) atTop (𝓝 0) := by
  have hp := thm2_condLaw_quiet_pos M
  have hp1 : 0 ≤ 1 - M.condLaw (M.quiet univ) := by
    have := thm2_real_none hH 1
    rw [pow_one] at this
    rw [← this]
    exact measureReal_nonneg
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hp1 (by linarith)

/-- The probability that none of the first `k` families has the history with no event tends to
`0`. -/
private theorem thm2_tendsto_none (hH : IsGDLSample M P H) :
    Tendsto (fun k => P (⋂ i ∈ range k, (H i ⁻¹' {M.quiet univ})ᶜ)) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (thm2_tendsto_pow hH)
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun k => ?_
  rw [← thm2_real_none hH k, ofReal_measureReal]

/-- **Some family has no event**, almost surely: the probability that none of the first `k`
families has the history with no event is `(1 - p)^k`, which tends to `0`. -/
private theorem thm2_ae_exists_quiet (hH : IsGDLSample M P H) :
    ∀ᵐ ω ∂P, ∃ i, H i ω = M.quiet univ := by
  set q := M.quiet univ
  have hnone := thm2_real_none hH
  rw [ae_iff]
  have hle : ∀ k, P.real {ω | ¬ ∃ i, H i ω = q} ≤ (1 - M.condLaw q) ^ k := by
    intro k
    rw [← hnone k]
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq, not_exists] at hω
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact fun i _ => hω i
  have h0 : P.real {ω | ¬ ∃ i, H i ω = q} ≤ 0 := ge_of_tendsto' (thm2_tendsto_pow hH) hle
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)

/-- Almost surely, every family has a history of positive probability. -/
private theorem thm2_ae_pos (hH : IsGDLSample M P H) :
    ∀ᵐ ω ∂P, ∀ i, M.condLaw (H i ω) ≠ 0 := by
  have := thm2_countable
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hset : {ω | ¬ M.condLaw (H i ω) ≠ 0} =
      ⋃ h ∈ {h : History | M.condLaw h = 0}, H i ⁻¹' {h} := by
    ext ω
    simp
  rw [hset, measure_biUnion_null_iff (Set.to_countable _)]
  intro h hh
  exact (measureReal_eq_zero_iff).1 (by rw [hH.law i h]; exact hh)

/-- Almost surely, for all large `k`, the first `k` families have histories of positive probability
and one of them has no event. -/
private theorem thm2_ae_eventually (hH : IsGDLSample M P H) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ i₀ : Fin k, H i₀ ω = M.quiet univ ∧
      ∀ i : Fin k, M.condLaw (H i ω) ≠ 0 := by
  filter_upwards [thm2_ae_exists_quiet hH, thm2_ae_pos hH] with ω ⟨i₀, hi₀⟩ hpos
  filter_upwards [eventually_gt_atTop i₀] with k hk
  exact ⟨⟨i₀, hk⟩, hi₀, fun i => hpos i⟩

end Probability

/-- **Theorem 2** (`thm2`). Under the GDL model, the solution of the MLQST problem is a statistically
consistent estimator of the species tree for correctly rooted and tagged gene trees: the probability
that the unrooted species tree is the only optimal solution tends to `1`.

The paper's argument (every SQ matches the species tree, Proposition 3) gives that the species
tree is optimal on every input (`GDLModel.plScore_le`).

Departure from the paper: consistency also needs that no other tree is optimal, which the paper's
argument does not give: when the loss rate is positive, samples on which another tree ties with the
species tree have positive probability (E5 in the report). The proof adds this step, the argument of
DISCO's proof of its Theorem 1 (Willson et al., Syst. Biol. 2022). With probability tending to `1`,
one of the families has the history with no event, whose gene tree has one gene in each species,
only speciations and the topology of the species tree; there the per-locus score of a binary tree
counts the quartet trees it shares with the species tree (Claim 2), and every other binary tree
misses one, so the species tree scores strictly more than every other binary tree. -/
theorem theorem2 (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ∀ T, IsMLQSTOptimal (gdlTrees M H k ω) T ↔
      T = unroot M.σ.clusters}) atTop (𝓝 1) := by
  refine Astral.tendsto_measure_of_ae_eventually ?_
  filter_upwards [thm2_ae_eventually hH] with ω hω
  filter_upwards [hω] with k ⟨i₀, hi₀, hpos⟩
  exact thm2_isMLQSTOptimal_iff M (thm2_uniqueMax M hpos hi₀)

/-- **Theorem 2, ASTRAL-Pro** (`thm2:returns`, with Theorem 1). The probability that ASTRAL-Pro with all
bipartitions returns the unrooted species tree, whatever its rule for breaking ties, tends to `1`. -/
theorem theorem2_returns (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ProReturns (gdlTrees M H k ω) Astral.allBipartitions
      (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  -- on the event of Theorem 2, ASTRAL-Pro returns the species tree (Theorem 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (theorem2 M hH) tendsto_const_nhds
    (fun k => measure_mono_ae ?_) fun k => prob_le_one
  filter_upwards [thm2_ae_pos hH] with ω hpos hω
  exact thm2_returns_of M (fun i => (M.prop3 (hpos i)).1) hω

/-- **Restricting to `X`** (`sc:X`). ASTRAL-Pro with the search space of Algorithm 2 is statistically
consistent under GDL, whatever ASTRAL-III's methods add to `X` and for every tree completion that
leaves a binary tree on all the species unchanged: each bipartition of the species tree appears in `X` with
probability tending to `1`.

With probability tending to `1`, the unrooted species tree is the only optimal solution (Theorem 2)
and some family has no event. The gene tree of that family has no duplication and one gene in each
species, so `SampleFull` gives the tree itself, the species tree, which the completion leaves
unchanged: `X` holds every bipartition of the species tree, and ASTRAL-Pro returns the optimum
restricted to `X` (Theorem 1), which is the species tree. -/
theorem theorem2_buildX (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H)
    (𝒳₃ : ℕ → Ω → Finset (Finset (Finset X))) (h𝒳₃ : ∀ k ω, ∀ b ∈ 𝒳₃ k ω, Astral.IsBipartition b)
    (complete : Finset (Finset X) → Finset (Finset X))
    (hc : ∀ t, IsBinaryHierarchy t → complete t = t) :
    Tendsto (fun k => P {ω | ProReturns (gdlTrees M H k ω)
      (buildX (gdlTrees M H k ω) (𝒳₃ k ω) complete) (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  -- on the event of Theorem 2, ASTRAL-Pro returns the species tree unless no family has no event
  refine thm2_tendsto_one (theorem2 M hH) (thm2_tendsto_none hH)
    (fun k => (measure_mono_ae ?_).trans (measure_union_le _ _)) fun k => prob_le_one
  filter_upwards [thm2_ae_pos hH] with ω hpos hω
  by_cases hnone : ω ∈ ⋂ i ∈ range k, (H i ⁻¹' {M.quiet univ})ᶜ
  · exact Or.inr hnone
  refine Or.inl ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, H i₀ ω = M.quiet univ := by
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
      mem_range, not_forall, not_not] at hnone
    obtain ⟨i, hi, h⟩ := hnone
    exact ⟨⟨i, hi⟩, h⟩
  set 𝒢 := gdlTrees M H k ω
  have hω : ∀ T, IsMLQSTOptimal 𝒢 T ↔ T = unroot M.σ.clusters := hω
  have h𝒢 : ∀ i, (𝒢 i).IsTagged := fun i => (M.prop3 (hpos i)).1
  have hTs := thm2_isBinaryTree M
  -- the bipartitions of `X`
  have h𝒳 : ∀ b ∈ buildX 𝒢 (𝒳₃ k ω) complete, Astral.IsBipartition b := by
    intro b hb
    rcases mem_union.1 hb with hb | hb
    · exact h𝒳₃ k ω b hb
    · obtain ⟨i, -, hb⟩ := mem_biUnion.1 hb
      obtain ⟨t, -, hb⟩ := mem_biUnion.1 hb
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
      exact ⟨A, (mem_filter.1 hA).2.1, (mem_filter.1 hA).2.2, rfl⟩
  -- `SampleFull` on the family with no event gives the species tree
  have hsample : (𝒢 i₀).sampleFull univ = {M.σ.clusters} := by
    have hcond : M.condLaw (M.quiet univ) ≠ 0 := (thm2_condLaw_quiet_pos M).ne'
    have hG : 𝒢 i₀ = M.obs (M.quiet univ) := by
      change M.obs (H i₀ ω) = _
      rw [hi₀]
    rw [hG, GeneTree.sampleFull_of_injective (M.prop3 hcond).1 M.thm2_bijective_label_quiet.1,
      M.thm2_image_species_quiet]
  have hdraw : Astral.DrawsFrom (unroot M.σ.clusters) (buildX 𝒢 (𝒳₃ k ω) complete) := by
    intro A hA
    refine mem_union_right _ (mem_biUnion.2 ⟨i₀, mem_univ _, ?_⟩)
    rw [hsample, singleton_biUnion,
      hc _ ⟨⟨M.σ.univ_mem, M.σ.singleton_mem, M.σ.nonempty_of_mem, M.σ.laminar⟩, M.binary⟩]
    have hU := hTs.isUnrootedTree
    refine mem_image.2 ⟨A, mem_filter.2 ⟨hA, hU.nonempty_of_mem hA, ?_⟩, rfl⟩
    exact hU.nonempty_of_mem (compl_mem_unroot.2 hA)
  -- the optimum restricted to `X` scores as much as the species tree, so it is optimal
  obtain ⟨hex, hopt⟩ := theorem1_restricted 𝒢 h𝒢 h𝒳 ⟨_, hTs, hdraw⟩
  refine ⟨hex, fun T hT => (hω T).1 ⟨(hopt T hT).isBinaryTree, fun T' hT' => ?_⟩⟩
  exact (((hω _).2 rfl).le T' hT').trans ((hopt T hT).le _ hTs hdraw)

/-- Rerooting on the branch above `C`, or keeping the root when `C` is all the genes. -/
def GeneTree.rerootOrKeep (G : GeneTree X) (C : Finset (Fin G.m)) : GeneTree X :=
  if C = univ then G else G.reroot C

/-- **Partially correct rooting** (`res:partial-root`). ASTRAL-Pro stays statistically consistent
when each observed gene tree is rerooted on a branch whose upper end and the path from it to the true
root are speciations (Claim 1).

By Claim 1, each rerooted gene tree is a tagged tree with the per-locus scores of the observed gene
tree, so the objective is the same function of the species tree as for the correct rootings. On the
event of Theorem 2, the unrooted species tree is then the only optimal solution for the rerooted
trees, and ASTRAL-Pro returns it (Theorem 1). -/
theorem theorem2_partial_root (M : GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → History} (hH : IsGDLSample M P H)
    (C : ∀ h : History, Finset (Fin (M.obs h).m))
    (hC : ∀ h, C h ∈ (M.obs h).clusters ∧
      ∀ V ∈ (M.obs h).internal, C h ⊂ V → (M.obs h).spec V = true) :
    Tendsto (fun k => P {ω | ProReturns (fun i : Fin k => (M.obs (H i ω)).rerootOrKeep
      (C (H i ω))) Astral.allBipartitions (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (theorem2 M hH) tendsto_const_nhds
    (fun k => measure_mono_ae ?_) fun k => prob_le_one
  filter_upwards [thm2_ae_pos hH] with ω hpos hω
  have hω : ∀ T, IsMLQSTOptimal (gdlTrees M H k ω) T ↔ T = unroot M.σ.clusters := hω
  -- each rerooted tree is tagged and has the scores of the observed tree
  have hre : ∀ i : Fin k, ((M.obs (H i ω)).rerootOrKeep (C (H i ω))).IsTagged ∧
      ∀ T, ((M.obs (H i ω)).rerootOrKeep (C (H i ω))).plScore T = (M.obs (H i ω)).plScore T := by
    intro i
    have hG := (M.prop3 (hpos i)).1
    unfold GeneTree.rerootOrKeep
    split_ifs with hCu
    · exact ⟨hG, fun _ => rfl⟩
    · exact GeneTree.claim1_general hG (hC (H i ω)).1 hCu (hC (H i ω)).2
  refine thm2_returns_of M (fun i => (hre i).1) fun T => ?_
  rw [thm2_isMLQSTOptimal_congr (𝒢 := gdlTrees M H k ω)
    (fun T => sum_congr rfl fun i _ => (hre i).2 T), hω]

end AstralPro
