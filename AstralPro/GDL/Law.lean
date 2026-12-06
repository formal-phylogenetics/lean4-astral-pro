module

public import AstralPro.GDL.Model
public import Mathlib.Probability.Independence.Basic

/-!
# The GDL model is a probability distribution

The probabilities `GDLModel.edgeProb` of the histories of a lineage, given by conditioning on its
first event, add up to `1`: the linear birth–death process does not explode on an edge of finite
length (`hasSum_law`). The family survives with positive probability, so the law conditioned on
survival is a probability distribution (`hasSum_condLaw`), and independent samples of it exist
(`exists_isGDLSample`). The history with no event has probability `e^{-(λ+μ)L}` (`law_quiet`).

The total mass is proved cluster by cluster, children first. On the edge above a cluster whose
children's histories have total mass `1`, let `E_n(t)` be the mass of the histories with at most `n`
nested duplications on the edge, at time `t` before its lower end. Conditioning on the first event
gives `E_{n+1}(t) = ∫_0^t μ e^{-(λ+μ)s} ds + ∫_0^t λ e^{-(λ+μ)s} E_n(t-s)^2 ds + e^{-(λ+μ)t}`, so
`E_n(t) ≤ 1` by induction on `n`, and `1 - x^2 ≤ 2(1 - x)` on `[0, 1]` gives
`1 - E_n(t) ≤ (2λt)^n / n!`, which tends to `0`.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped ENNReal Nat
open AstralProChallenge (IsGDLSample)

variable {X : Type*} [Fintype X] [DecidableEq X]

namespace GDLModel

variable (M : GDLModel X)

open AstralProChallenge.GDLModel (edge right edgeProb quiet genes)

/-! ### The species tree -/

private theorem law_isHierarchy : Phylogenetics.IsHierarchy M.σ.clusters :=
  ⟨M.σ.univ_mem, M.σ.singleton_mem, M.σ.nonempty_of_mem, M.σ.laminar⟩

/-- The children of an internal node of the species tree are its left and right clusters. -/
private theorem law_childClusters {A : Finset X} (hA : A ∈ M.σ.clusters) (h2 : 2 ≤ #A) :
    Phylogenetics.childClusters M.σ.clusters A = {M.left A, M.right A} ∧
      Disjoint (M.left A) (M.right A) ∧ M.left A ∪ M.right A = A := by
  obtain ⟨B, hB, C, hC, hBC, hBCA⟩ := M.binary A hA h2
  have hch : Phylogenetics.childClusters M.σ.clusters A = {B, C} :=
    (law_isHierarchy M).childClusters_eq_pair hB hC hBC hBCA
  have hl : M.left A ∈ Phylogenetics.childClusters M.σ.clusters A := M.left_mem A hA h2
  rw [hch, mem_insert, mem_singleton] at hl
  rcases hl with hl | hl
  · have hr : M.right A = C := by
      rw [right, hl, ← hBCA, union_sdiff_left, sdiff_eq_self_of_disjoint hBC.symm]
    rw [hl, hr]
    exact ⟨hch, hBC, hBCA⟩
  · have hr : M.right A = B := by
      rw [right, hl, ← hBCA, union_sdiff_right, sdiff_eq_self_of_disjoint hBC]
    rw [hl, hr, pair_comm]
    exact ⟨hch, hBC.symm, by rw [union_comm, hBCA]⟩

/-- The left and right clusters of an internal node are clusters strictly inside it, and every
cluster strictly inside it is inside one of them. -/
private theorem law_children {A : Finset X} (hA : A ∈ M.σ.clusters) (h2 : 2 ≤ #A) :
    M.left A ∈ M.σ.clusters ∧ M.right A ∈ M.σ.clusters ∧ M.left A ⊂ A ∧ M.right A ⊂ A ∧
      Disjoint (M.left A) (M.right A) ∧ M.left A ∪ M.right A = A ∧
      ∀ B ∈ M.σ.clusters, B ⊂ A → B ⊆ M.left A ∨ B ⊆ M.right A := by
  obtain ⟨hch, hdisj, hunion⟩ := law_childClusters M hA h2
  have hmem : ∀ B, B ∈ Phylogenetics.childClusters M.σ.clusters A →
      B ∈ M.σ.clusters ∧ B ⊂ A := fun B hB => by
    rw [Phylogenetics.mem_childClusters] at hB
    exact ⟨hB.1, hB.2.1⟩
  have hL := hmem (M.left A) (by rw [hch]; simp)
  have hR := hmem (M.right A) (by rw [hch]; simp)
  refine ⟨hL.1, hR.1, hL.2, hR.2, hdisj, hunion, fun B hB hBA => ?_⟩
  obtain ⟨C, hC, hBC⟩ := (law_isHierarchy M).exists_mem_childClusters_superset hB hBA
  rw [hch, mem_insert, mem_singleton] at hC
  rcases hC with rfl | rfl
  · exact Or.inl hBC
  · exact Or.inr hBC

private theorem law_edge_nonneg {A : Finset X} (hA : A ∈ M.σ.clusters) : 0 ≤ M.edge A := by
  unfold edge
  split_ifs with h
  · exact M.top_nonneg
  · exact (M.σ.length_pos A hA h).le

/-! ### Continuity and nonnegativity -/

/-- The probability of a history is a continuous function of the time to the end of the edge. -/
private theorem law_continuous (h : History) : ∀ A, Continuous fun t => M.edgeProb A t h := by
  induction h with
  | loss =>
    intro A
    simp only [edgeProb]
    exact intervalIntegral.continuous_primitive
      (fun a b => (by fun_prop : Continuous fun s =>
        M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s)).intervalIntegrable a b) 0
  | dup h₁ h₂ ih₁ ih₂ =>
    intro A
    simp only [edgeProb]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t s => M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s) *
        (M.edgeProb A (t - s) h₁ * M.edgeProb A (t - s) h₂)) ?_ continuous_id
    have hsub : Continuous fun p : ℝ × ℝ => p.1 - p.2 := continuous_fst.sub continuous_snd
    exact (continuous_const.mul ((continuous_const.mul continuous_snd).rexp)).mul
      (((ih₁ A).comp hsub).mul ((ih₂ A).comp hsub))
  | spec h₁ h₂ _ _ =>
    intro A
    simp only [edgeProb]
    split_ifs
    · fun_prop
    · fun_prop
  | leaf =>
    intro A
    simp only [edgeProb]
    split_ifs
    · fun_prop
    · fun_prop

/-- The probability of a history is nonnegative at nonnegative times. -/
private theorem law_edgeProb_nonneg (h : History) :
    ∀ A ∈ M.σ.clusters, ∀ t, 0 ≤ t → 0 ≤ M.edgeProb A t h := by
  induction h with
  | loss =>
    intro A _ t ht
    simp only [edgeProb]
    exact intervalIntegral.integral_nonneg ht fun s _ =>
      mul_nonneg M.lossRate_nonneg (Real.exp_pos _).le
  | dup h₁ h₂ ih₁ ih₂ =>
    intro A hA t ht
    simp only [edgeProb]
    exact intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (mul_nonneg M.dupRate_nonneg (Real.exp_pos _).le)
        (mul_nonneg (ih₁ A hA _ (by linarith [hs.2])) (ih₂ A hA _ (by linarith [hs.2])))
  | spec h₁ h₂ ih₁ ih₂ =>
    intro A hA t _
    simp only [edgeProb]
    split_ifs with h2
    · obtain ⟨hL, hR, -⟩ := law_children M hA h2
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (ih₁ _ hL _ (law_edge_nonneg M hL)) (ih₂ _ hR _ (law_edge_nonneg M hR)))
    · exact le_rfl
  | leaf =>
    intro A _ t _
    simp only [edgeProb]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl

/-! ### The history with no event -/

private theorem law_quiet_spec {A : Finset X} (hA : A ∈ M.σ.clusters) (h2 : 2 ≤ #A) :
    M.quiet A = .spec (M.quiet (M.left A)) (M.quiet (M.right A)) := by
  obtain ⟨-, -, hL, hR, -⟩ := law_children M hA h2
  rw [quiet, ite_eq_left ⟨h2, card_lt_card hL, card_lt_card hR⟩]

private theorem law_quiet_leaf {A : Finset X} (h2 : ¬ 2 ≤ #A) : M.quiet A = .leaf := by
  rw [quiet, ite_eq_right fun h => h2 h.1]

/-- The clusters inside an internal node `A` are `A` and the clusters inside its two children. -/
private theorem law_sum_below {A : Finset X} (hA : A ∈ M.σ.clusters) (h2 : 2 ≤ #A) (f : Finset X → ℝ) :
    ∑ B ∈ M.σ.clusters with B ⊆ A, f B =
      f A + (∑ B ∈ M.σ.clusters with B ⊆ M.left A, f B +
        ∑ B ∈ M.σ.clusters with B ⊆ M.right A, f B) := by
  obtain ⟨hL, hR, hLA, hRA, hdisj, -, hcov⟩ := law_children M hA h2
  have hnotin : A ∉ (M.σ.clusters.filter (· ⊆ M.left A)) ∪ M.σ.clusters.filter (· ⊆ M.right A) := by
    simp only [mem_union, mem_filter, not_or, not_and]
    exact ⟨fun _ h => not_subset_of_ssubset hLA h, fun _ h => not_subset_of_ssubset hRA h⟩
  have hdisj' : Disjoint (M.σ.clusters.filter (· ⊆ M.left A))
      (M.σ.clusters.filter (· ⊆ M.right A)) := by
    rw [disjoint_filter]
    intro B hB hBL hBR
    obtain ⟨x, hx⟩ := M.σ.nonempty_of_mem B hB
    exact disjoint_left.1 hdisj (hBL hx) (hBR hx)
  have hset : M.σ.clusters.filter (· ⊆ A) = insert A
      ((M.σ.clusters.filter (· ⊆ M.left A)) ∪ M.σ.clusters.filter (· ⊆ M.right A)) := by
    ext B
    simp only [mem_filter, mem_insert, mem_union]
    constructor
    · rintro ⟨hB, hBA⟩
      rcases hBA.eq_or_ssubset with rfl | hBA
      · exact Or.inl rfl
      · rcases hcov B hB hBA with h | h
        · exact Or.inr (Or.inl ⟨hB, h⟩)
        · exact Or.inr (Or.inr ⟨hB, h⟩)
    · rintro (rfl | ⟨hB, h⟩ | ⟨hB, h⟩)
      · exact ⟨hA, subset_refl _⟩
      · exact ⟨hB, h.trans hLA.subset⟩
      · exact ⟨hB, h.trans hRA.subset⟩
  rw [hset, sum_insert hnotin, sum_union hdisj']

/-- The history with no event below the edge above `A` has probability `e^{-(λ+μ) L}`, where `L`
is the total length of the edges above the clusters inside `A`. -/
private theorem law_edgeProb_quiet (A : Finset X) (hA : A ∈ M.σ.clusters) :
    M.edgeProb A (M.edge A) (M.quiet A) =
      Real.exp (-(M.dupRate + M.lossRate) * ∑ B ∈ M.σ.clusters with B ⊆ A, M.edge B) := by
  induction A using Finset.strongInduction with
  | H A ih =>
  by_cases h2 : 2 ≤ #A
  · obtain ⟨hL, hR, hLA, hRA, -⟩ := law_children M hA h2
    rw [law_quiet_spec M hA h2, edgeProb, ite_eq_left h2, ih _ hLA hL, ih _ hRA hR, ← Real.exp_add,
      ← Real.exp_add, law_sum_below M hA h2]
    ring_nf
  · have h1 : #A = 1 := by
      have := (M.σ.nonempty_of_mem A hA).card_pos
      omega
    rw [law_quiet_leaf M h2, edgeProb, ite_eq_left h1]
    have hset : M.σ.clusters.filter (· ⊆ A) = {A} := by
      ext B
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hB, hBA⟩
        exact eq_of_subset_of_card_le hBA (h1 ▸ (M.σ.nonempty_of_mem B hB).card_pos)
      · rintro rfl
        exact ⟨hA, subset_refl _⟩
    rw [hset, sum_singleton]

/-- Each lineage of the history with no event leaves a gene at every leaf below it. -/
private theorem law_genes_quiet (A : Finset X) (hA : A.Nonempty) : M.genes A (M.quiet A) ≠ [] := by
  induction A using Finset.strongInduction with
  | H A ih =>
  rw [quiet]
  split_ifs with hc
  · obtain ⟨-, hL, hR⟩ := hc
    have hRA : M.right A ⊂ A :=
      ssubset_of_subset_of_ne sdiff_subset fun h => by rw [h] at hR; exact lt_irrefl _ hR
    have hRne : (M.right A).Nonempty := by
      rw [right, sdiff_nonempty]
      exact fun h => absurd (card_le_card h) (not_le.2 hL)
    rw [genes]
    exact fun h => ih _ hRA hRne (List.append_eq_nil_iff.1 h).2
  · rw [genes]
    simpa [Finset.toList_eq_nil] using hA.ne_empty

/-! ### Analysis on an edge -/

/-- An injective code of the histories in `ℕ`. -/
private def law_code : History → ℕ
  | .loss => 0
  | .leaf => 1
  | .dup h₁ h₂ => 4 * Nat.pair (law_code h₁) (law_code h₂) + 2
  | .spec h₁ h₂ => 4 * Nat.pair (law_code h₁) (law_code h₂) + 3

private theorem law_code_injective : Function.Injective law_code := by
  intro x
  induction x with
  | loss => intro y hy; cases y <;> simp only [law_code] at hy <;> first | rfl | omega
  | leaf => intro y hy; cases y <;> simp only [law_code] at hy <;> first | rfl | omega
  | dup a b iha ihb =>
    intro y hy
    cases y with
    | dup c d =>
      simp only [law_code] at hy
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 (by omega :
        Nat.pair (law_code a) (law_code b) = Nat.pair (law_code c) (law_code d))
      rw [iha h₁, ihb h₂]
    | _ => simp only [law_code] at hy; omega
  | spec a b iha ihb =>
    intro y hy
    cases y with
    | spec c d =>
      simp only [law_code] at hy
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 (by omega :
        Nat.pair (law_code a) (law_code b) = Nat.pair (law_code c) (law_code d))
      rw [iha h₁, ihb h₂]
    | _ => simp only [law_code] at hy; omega

private theorem law_countable : Countable History := law_code_injective.countable

attribute [local instance] law_countable

/-- The number of nested duplications of a history on the current edge (the duplications below a
speciation are not counted). -/
private def law_depth : History → ℕ
  | .dup h₁ h₂ => max (law_depth h₁) (law_depth h₂) + 1
  | _ => 0

/-- A sum over the histories, split by their first event. -/
private theorem law_tsum_history (F : History → ℝ≥0∞) :
    ∑' h, F h = F .loss + ∑' p : History × History, F (.dup p.1 p.2) +
      (∑' p : History × History, F (.spec p.1 p.2) + F .leaf) := by
  let e : (Unit ⊕ (History × History)) ⊕ ((History × History) ⊕ Unit) ≃ History :=
    { toFun := fun x => match x with
        | .inl (.inl _) => .loss
        | .inl (.inr p) => .dup p.1 p.2
        | .inr (.inl p) => .spec p.1 p.2
        | .inr (.inr _) => .leaf
      invFun := fun h => match h with
        | .loss => .inl (.inl ())
        | .dup a b => .inl (.inr (a, b))
        | .spec a b => .inr (.inl (a, b))
        | .leaf => .inr (.inr ())
      left_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }
  rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp [e]

/-- A set integral on `(0, t]` of a continuous nonnegative function, in `ℝ≥0∞`. -/
private theorem law_lintegral_ofReal {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t)
    (hnn : ∀ s ∈ Set.Ioc 0 t, 0 ≤ g s) :
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (g s) = ENNReal.ofReal (∫ s in (0)..t, g s) := by
  rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
    ((hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]

/-- On an edge of length `t`, a lineage is lost, duplicates, or has no event, with probabilities
adding up to `1`. -/
private theorem law_integral_rate (t : ℝ) :
    (∫ s in (0)..t, M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s)) +
      (∫ s in (0)..t, M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) +
      Real.exp (-(M.dupRate + M.lossRate) * t) = 1 := by
  set r := M.dupRate + M.lossRate with hr
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s => -Real.exp (-r * s)) (r * Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => -r * s) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    convert h1.exp.neg using 1
    ring
  have hint : ∀ c : ℝ, IntervalIntegrable (fun s => c * Real.exp (-r * s)) volume 0 t :=
    fun c => (by fun_prop : Continuous fun s => c * Real.exp (-r * s)).intervalIntegrable _ _
  have hsum : (∫ s in (0)..t, M.lossRate * Real.exp (-r * s)) +
      (∫ s in (0)..t, M.dupRate * Real.exp (-r * s)) = ∫ s in (0)..t, r * Real.exp (-r * s) := by
    rw [← intervalIntegral.integral_add (hint _) (hint _)]
    congr 1
    ext s
    rw [hr]
    ring
  rw [hsum, intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun s => r * Real.exp (-r * s))
    hd (hint r)]
  simp

private theorem law_loss_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ s in (0)..t, M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s) :=
  intervalIntegral.integral_nonneg ht fun _ _ => mul_nonneg M.lossRate_nonneg (Real.exp_pos _).le

/-- `law_integral_rate` in `ℝ≥0∞`, with the duplications as a set integral. -/
private theorem law_one_eq {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (∫ s in (0)..t, M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s)) +
      (∫⁻ s in Set.Ioc 0 t,
        ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s))) +
      ENNReal.ofReal (Real.exp (-(M.dupRate + M.lossRate) * t)) = 1 := by
  have hdup : 0 ≤ ∫ s in (0)..t, M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s) :=
    intervalIntegral.integral_nonneg ht fun _ _ =>
      mul_nonneg M.dupRate_nonneg (Real.exp_pos _).le
  rw [law_lintegral_ofReal (by fun_prop) ht
      (fun s _ => mul_nonneg M.dupRate_nonneg (Real.exp_pos _).le),
    ← ENNReal.ofReal_add (law_loss_nonneg M ht) hdup,
    ← ENNReal.ofReal_add (add_nonneg (law_loss_nonneg M ht) hdup) (Real.exp_pos _).le,
    law_integral_rate, ENNReal.ofReal_one]

/-- The mass of the histories with at most `n` nested duplications on the edge above `A`. -/
private def law_trunc (A : Finset X) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' h, if law_depth h ≤ n then ENNReal.ofReal (M.edgeProb A t h) else 0

/-- The histories with no event on the edge above `A` (a speciation or a leaf at its lower end)
have total probability `e^{-(λ+μ) t}`: the histories below the lower end have total mass `1`. -/
private def law_terminal (A : Finset X) : Prop :=
  ∀ t, ∑' p : History × History, ENNReal.ofReal (M.edgeProb A t (.spec p.1 p.2)) +
    ENNReal.ofReal (M.edgeProb A t .leaf) =
      ENNReal.ofReal (Real.exp (-(M.dupRate + M.lossRate) * t))

private theorem law_measurable_trunc_term (A : Finset X) (n : ℕ) (h : History) (t : ℝ) :
    Measurable fun s => if law_depth h ≤ n then ENNReal.ofReal (M.edgeProb A (t - s) h) else 0 := by
  by_cases hc : law_depth h ≤ n
  · simp only [hc, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp
      ((law_continuous M h A).comp (continuous_const.sub continuous_id)).measurable
  · simp only [hc, ↓reduceIte]
    exact measurable_const

/-- The term of a duplication, with its two subhistories of depth at most `n`. -/
private theorem law_dup_term {A : Finset X} (hA : A ∈ M.σ.clusters) (n : ℕ) (h₁ h₂ : History)
    {t : ℝ} (ht : 0 ≤ t) :
    (if law_depth (.dup h₁ h₂) ≤ n + 1 then ENNReal.ofReal (M.edgeProb A t (.dup h₁ h₂)) else 0) =
      ∫⁻ s in Set.Ioc 0 t,
        ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) *
          ((if law_depth h₁ ≤ n then ENNReal.ofReal (M.edgeProb A (t - s) h₁) else 0) *
            (if law_depth h₂ ≤ n then ENNReal.ofReal (M.edgeProb A (t - s) h₂) else 0)) := by
  have hd : law_depth (.dup h₁ h₂) ≤ n + 1 ↔ law_depth h₁ ≤ n ∧ law_depth h₂ ≤ n := by
    simp only [law_depth, add_le_add_iff_right, max_le_iff]
  by_cases hc : law_depth h₁ ≤ n ∧ law_depth h₂ ≤ n
  · simp only [hd.2 hc, hc.1, hc.2, ↓reduceIte]
    rw [edgeProb, ← law_lintegral_ofReal _ ht]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hts : 0 ≤ t - s := by linarith [hs.2]
      rw [ENNReal.ofReal_mul (mul_nonneg M.dupRate_nonneg (Real.exp_pos _).le),
        ENNReal.ofReal_mul (law_edgeProb_nonneg M h₁ A hA _ hts)]
    · intro s hs
      have hts : 0 ≤ t - s := by linarith [hs.2]
      exact mul_nonneg (mul_nonneg M.dupRate_nonneg (Real.exp_pos _).le)
        (mul_nonneg (law_edgeProb_nonneg M h₁ A hA _ hts) (law_edgeProb_nonneg M h₂ A hA _ hts))
    · have hsub : Continuous fun s : ℝ => t - s := continuous_const.sub continuous_id
      exact (continuous_const.mul ((continuous_const.mul continuous_id).rexp)).mul
        (((law_continuous M h₁ A).comp hsub).mul ((law_continuous M h₂ A).comp hsub))
  · rw [ite_eq_right fun h => hc (hd.1 h)]
    rcases not_and_or.1 hc with h | h
    · simp [h]
    · simp [h]

private theorem law_trunc_zero {A : Finset X} (hterm : law_terminal M A) (t : ℝ) :
    law_trunc M A 0 t =
      ENNReal.ofReal (∫ s in (0)..t, M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s)) +
        ENNReal.ofReal (Real.exp (-(M.dupRate + M.lossRate) * t)) := by
  have h0 : ∀ p : History × History, (if law_depth (.dup p.1 p.2) ≤ 0 then
      ENNReal.ofReal (M.edgeProb A t (.dup p.1 p.2)) else 0) = 0 := fun p =>
    ite_eq_right (by simp [law_depth])
  rw [law_trunc, law_tsum_history, tsum_congr h0, tsum_zero, add_zero]
  simp only [law_depth, le_refl, ite_eq_left]
  rw [hterm t, edgeProb]

private theorem law_trunc_succ {A : Finset X} (hA : A ∈ M.σ.clusters) (hterm : law_terminal M A)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    law_trunc M A (n + 1) t =
      ENNReal.ofReal (∫ s in (0)..t, M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s)) +
        (∫⁻ s in Set.Ioc 0 t,
          ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) *
            law_trunc M A n (t - s) ^ 2) +
        ENNReal.ofReal (Real.exp (-(M.dupRate + M.lossRate) * t)) := by
  have hdup : ∀ p : History × History, (if law_depth (.dup p.1 p.2) ≤ n + 1 then
      ENNReal.ofReal (M.edgeProb A t (.dup p.1 p.2)) else 0) =
      ∫⁻ s in Set.Ioc 0 t,
        ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) *
          ((if law_depth p.1 ≤ n then ENNReal.ofReal (M.edgeProb A (t - s) p.1) else 0) *
            (if law_depth p.2 ≤ n then ENNReal.ofReal (M.edgeProb A (t - s) p.2) else 0)) :=
    fun p => law_dup_term M hA n p.1 p.2 ht
  have hmeas : ∀ p : History × History, AEMeasurable (fun s =>
      ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) *
        ((if law_depth p.1 ≤ n then ENNReal.ofReal (M.edgeProb A (t - s) p.1) else 0) *
          (if law_depth p.2 ≤ n then ENNReal.ofReal (M.edgeProb A (t - s) p.2) else 0)))
      (volume.restrict (Set.Ioc 0 t)) := fun p =>
    ((ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun s =>
        M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)).measurable).mul
      ((law_measurable_trunc_term M A n p.1 t).mul
        (law_measurable_trunc_term M A n p.2 t))).aemeasurable
  rw [law_trunc, law_tsum_history, tsum_congr hdup, ← lintegral_tsum hmeas]
  simp only [law_depth, zero_le, ite_eq_left]
  rw [hterm t, edgeProb]
  congr 2
  refine lintegral_congr fun s => ?_
  rw [ENNReal.tsum_mul_left, tsum_prod', sq, law_trunc, ← ENNReal.tsum_mul_right]
  congr 2
  funext a
  rw [← ENNReal.tsum_mul_left]

/-- The truncated masses are at most `1`. -/
private theorem law_trunc_le_one {A : Finset X} (hA : A ∈ M.σ.clusters)
    (hterm : law_terminal M A) (n : ℕ) : ∀ t, 0 ≤ t → law_trunc M A n t ≤ 1 := by
  induction n with
  | zero =>
    intro t ht
    rw [law_trunc_zero M hterm, ← law_one_eq M ht]
    exact add_le_add le_self_add le_rfl
  | succ n ih =>
    intro t ht
    rw [law_trunc_succ M hA hterm n ht, ← law_one_eq M ht]
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun s hs => ?_))
    calc ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) *
          law_trunc M A n (t - s) ^ 2
        ≤ ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) * 1 := by
          gcongr
          exact pow_le_one₀ zero_le (ih (t - s) (by linarith [hs.2]))
      _ = _ := mul_one _

private theorem law_one_le_sq {x y : ℝ≥0∞} (hx : x ≤ 1) (hxy : 1 ≤ x + y) :
    1 ≤ x ^ 2 + 2 * y := by
  by_cases hy : y = ⊤
  · simp [hy]
  lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top hx
  lift y to NNReal using hy
  have hx1 : x ≤ 1 := by exact_mod_cast hx
  have hxy1 : 1 ≤ x + y := by exact_mod_cast hxy
  have hx2 : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
  have hxy2 : 1 ≤ (x : ℝ) + y := by exact_mod_cast hxy1
  have h : (1 : ℝ) ≤ (x : ℝ) ^ 2 + 2 * y := by nlinarith
  have h' : 1 ≤ x ^ 2 + 2 * y := by exact_mod_cast h
  exact_mod_cast h'

/-- `∫_0^t 2λ (2λ(t-s))^n / n! ds = (2λt)^{n+1} / (n+1)!`. -/
private theorem law_poly (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (2 * M.dupRate) *
        ENNReal.ofReal ((2 * M.dupRate * (t - s)) ^ n / n !) =
      ENNReal.ofReal ((2 * M.dupRate * t) ^ (n + 1) / (n + 1)!) := by
  have hl := M.dupRate_nonneg
  have hcongr : Set.EqOn (fun s => ENNReal.ofReal (2 * M.dupRate) *
        ENNReal.ofReal ((2 * M.dupRate * (t - s)) ^ n / n !))
      (fun s => ENNReal.ofReal (2 * M.dupRate * ((2 * M.dupRate * (t - s)) ^ n / n !)))
      (Set.Ioc 0 t) := fun s _ => (ENNReal.ofReal_mul (by positivity)).symm
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, law_lintegral_ofReal (by fun_prop) ht
    fun s hs => by
      have : 0 ≤ t - s := by linarith [hs.2]
      positivity]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u => 2 * M.dupRate * ((2 * M.dupRate * u) ^ n / n !)) (a := 0) (b := t) t
  simp only [sub_self, sub_zero] at hsub
  rw [hsub]
  have hfun : (fun u => 2 * M.dupRate * ((2 * M.dupRate * u) ^ n / n !)) =
      fun u => (2 * M.dupRate) ^ (n + 1) / n ! * u ^ n := by
    funext u
    rw [mul_pow, pow_succ]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The truncated masses tend to `1`: the mass missing at depth `n` is at most
`(2λt)^n / n!`. -/
private theorem law_trunc_lower {A : Finset X} (hA : A ∈ M.σ.clusters)
    (hterm : law_terminal M A) (n : ℕ) :
    ∀ t, 0 ≤ t → 1 ≤ law_trunc M A n t + ENNReal.ofReal ((2 * M.dupRate * t) ^ n / n !) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hl := M.dupRate_nonneg
    have hmeas : Measurable fun s => ENNReal.ofReal (2 * M.dupRate) *
        ENNReal.ofReal ((2 * M.dupRate * (t - s)) ^ n / n !) :=
      measurable_const.mul (ENNReal.measurable_ofReal.comp (by fun_prop :
        Continuous fun s => (2 * M.dupRate * (t - s)) ^ n / n !).measurable)
    rw [law_trunc_succ M hA hterm n ht]
    calc (1 : ℝ≥0∞) = _ := (law_one_eq M ht).symm
      _ ≤ ENNReal.ofReal (∫ s in (0)..t,
              M.lossRate * Real.exp (-(M.dupRate + M.lossRate) * s)) +
            ((∫⁻ s in Set.Ioc 0 t,
              ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) *
                law_trunc M A n (t - s) ^ 2) +
            ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (2 * M.dupRate) *
              ENNReal.ofReal ((2 * M.dupRate * (t - s)) ^ n / n !)) +
            ENNReal.ofReal (Real.exp (-(M.dupRate + M.lossRate) * t)) := by
          refine add_le_add (add_le_add le_rfl ?_) le_rfl
          rw [← lintegral_add_right _ hmeas]
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2
            (Eventually.of_forall fun s hs => ?_))
          have hts : 0 ≤ t - s := by linarith [hs.2]
          have hs0 : 0 ≤ s := hs.1.le
          have hsq := law_one_le_sq (law_trunc_le_one M hA hterm n (t - s) hts) (ih (t - s) hts)
          have hw : ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s)) ≤
              ENNReal.ofReal M.dupRate := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : Real.exp (-(M.dupRate + M.lossRate) * s) ≤ 1 := Real.exp_le_one_iff.2 (by
              have := M.lossRate_nonneg
              nlinarith)
            nlinarith
          have h2 : ENNReal.ofReal (2 * M.dupRate) = 2 * ENNReal.ofReal M.dupRate := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          set w := ENNReal.ofReal (M.dupRate * Real.exp (-(M.dupRate + M.lossRate) * s))
          set x := law_trunc M A n (t - s)
          set y := ENNReal.ofReal ((2 * M.dupRate * (t - s)) ^ n / n !)
          calc w = w * 1 := (mul_one w).symm
            _ ≤ w * (x ^ 2 + 2 * y) := by gcongr
            _ = w * x ^ 2 + 2 * (w * y) := by ring
            _ ≤ w * x ^ 2 + 2 * (ENNReal.ofReal M.dupRate * y) := by gcongr
            _ = w * x ^ 2 + ENNReal.ofReal (2 * M.dupRate) * y := by rw [h2]; ring
      _ = _ := by rw [law_poly M n ht]; ring

/-- The histories of a lineage on an edge whose lower end has total mass `1` add up to `1`. -/
private theorem law_tsum_eq_one {A : Finset X} (hA : A ∈ M.σ.clusters)
    (hterm : law_terminal M A) {t : ℝ} (ht : 0 ≤ t) :
    ∑' h, ENNReal.ofReal (M.edgeProb A t h) = 1 := by
  have hle : ∀ n, law_trunc M A n t ≤ ∑' h, ENNReal.ofReal (M.edgeProb A t h) := fun n =>
    tsum_le_tsum fun h => by split_ifs <;> simp
  apply le_antisymm
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    calc ∑ h ∈ s, ENNReal.ofReal (M.edgeProb A t h)
        = ∑ h ∈ s, if law_depth h ≤ s.sup law_depth then
            ENNReal.ofReal (M.edgeProb A t h) else 0 :=
          sum_congr rfl fun h hh => (ite_eq_left (le_sup hh)).symm
      _ ≤ law_trunc M A (s.sup law_depth) t := sum_le_tsum _
      _ ≤ 1 := law_trunc_le_one M hA hterm _ t ht
  · have hp : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * M.dupRate * t) ^ n / n !)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * M.dupRate * t))
    have hlim : Tendsto (fun n => ∑' h, ENNReal.ofReal (M.edgeProb A t h) +
        ENNReal.ofReal ((2 * M.dupRate * t) ^ n / n !)) atTop
        (𝓝 (∑' h, ENNReal.ofReal (M.edgeProb A t h) + 0)) :=
      tendsto_const_nhds.add hp
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim fun n =>
      (law_trunc_lower M hA hterm n t ht).trans (add_le_add (hle n) le_rfl)

/-- **Total mass on an edge**: at a nonnegative time before the lower end of the edge above a
cluster, the probabilities of the histories of a lineage add up to `1`. -/
private theorem law_mass (A : Finset X) (hA : A ∈ M.σ.clusters) :
    ∀ t, 0 ≤ t → ∑' h, ENNReal.ofReal (M.edgeProb A t h) = 1 := by
  induction A using Finset.strongInduction with
  | H A ih =>
  intro t ht
  have hterm : law_terminal M A := by
    intro τ
    by_cases h2 : 2 ≤ #A
    · obtain ⟨hL, hR, hLA, hRA, -⟩ := law_children M hA h2
      have h1 : #A ≠ 1 := by omega
      have hspec : ∀ p : History × History, ENNReal.ofReal (M.edgeProb A τ (.spec p.1 p.2)) =
          ENNReal.ofReal (Real.exp (-(M.dupRate + M.lossRate) * τ)) *
            (ENNReal.ofReal (M.edgeProb (M.left A) (M.edge (M.left A)) p.1) *
              ENNReal.ofReal (M.edgeProb (M.right A) (M.edge (M.right A)) p.2)) := fun p => by
        rw [edgeProb, ite_eq_left h2, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (law_edgeProb_nonneg M _ _ hL _ (law_edge_nonneg M hL))]
      rw [tsum_congr hspec, ENNReal.tsum_mul_left, tsum_prod', edgeProb, ite_eq_right h1,
        ENNReal.ofReal_zero, add_zero]
      simp_rw [ENNReal.tsum_mul_left, ih _ hRA hR _ (law_edge_nonneg M hR), mul_one,
        ih _ hLA hL _ (law_edge_nonneg M hL), mul_one]
    · have h1 : #A = 1 := by
        have := (M.σ.nonempty_of_mem A hA).card_pos
        omega
      have hspec : ∀ p : History × History,
          ENNReal.ofReal (M.edgeProb A τ (.spec p.1 p.2)) = 0 := fun p => by
        rw [edgeProb, ite_eq_right h2, ENNReal.ofReal_zero]
      rw [tsum_congr hspec, tsum_zero, zero_add, edgeProb, ite_eq_left h1]
  exact law_tsum_eq_one M hA hterm ht

/-- **The GDL model is a probability distribution**: the probabilities of the histories of the
family add up to `1` (the birth–death process does not explode). -/
theorem hasSum_law : HasSum M.law 1 := by
  have h : ∑' x, ENNReal.ofReal (M.law x) = 1 := law_mass M univ M.σ.univ_mem M.top M.top_nonneg
  have hs := ENNReal.hasSum_toReal (f := fun x => ENNReal.ofReal (M.law x))
    (by rw [h]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, h, ENNReal.toReal_one] at hs
  have hf : (fun x => (ENNReal.ofReal (M.law x)).toReal) = M.law := funext fun x =>
    ENNReal.toReal_ofReal (law_edgeProb_nonneg M x univ M.σ.univ_mem M.top M.top_nonneg)
  rwa [hf] at hs
/-- The probabilities of the histories are nonnegative. -/
theorem law_nonneg (h : History) : 0 ≤ M.law h :=
  law_edgeProb_nonneg M h univ M.σ.univ_mem M.top M.top_nonneg

private theorem law_summable_survives :
    Summable fun h => if M.Survives h then M.law h else 0 :=
  Summable.of_nonneg_of_le (fun h => by split_ifs; exacts [law_nonneg M h, le_rfl])
    (fun h => by split_ifs; exacts [le_rfl, law_nonneg M h]) (hasSum_law M).summable

/-- The family survives with positive probability. -/
theorem survival_pos : 0 < M.survival := by
  have hX : (univ : Finset X).Nonempty := M.σ.nonempty_of_mem univ M.σ.univ_mem
  have hs : M.Survives (M.quiet univ) := law_genes_quiet M univ hX
  have hq : 0 < M.law (M.quiet univ) := by
    have h := law_edgeProb_quiet M univ M.σ.univ_mem
    have he : M.edge univ = M.top := ite_eq_left rfl
    rw [he] at h
    change 0 < M.edgeProb univ M.top (M.quiet univ)
    rw [h]
    exact Real.exp_pos _
  calc 0 < M.law (M.quiet univ) := hq
    _ = if M.Survives (M.quiet univ) then M.law (M.quiet univ) else 0 := (ite_eq_left hs).symm
    _ ≤ M.survival := (law_summable_survives M).le_tsum _ fun j _ => by
          split_ifs
          exacts [law_nonneg M j, le_rfl]
/-- The law conditioned on survival is a probability distribution. -/
theorem hasSum_condLaw : HasSum M.condLaw 1 := by
  have h : HasSum (fun h => if M.Survives h then M.law h else 0) M.survival :=
    (law_summable_survives M).hasSum
  have h' := h.div_const M.survival
  rw [div_self (survival_pos M).ne'] at h'
  convert h' using 1
  funext x
  unfold AstralProChallenge.GDLModel.condLaw
  split_ifs <;> simp
/-- **The history with no event** has probability `e^{-(λ+μ) L}`, where `L` is the total length of
the species tree, edge above the root included. -/
theorem law_quiet :
    M.law (M.quiet univ) =
      Real.exp (-(M.dupRate + M.lossRate) * ∑ A ∈ M.σ.clusters, M.edge A) := by
  have h := law_edgeProb_quiet M univ M.σ.univ_mem
  have he : M.edge univ = M.top := ite_eq_left rfl
  rw [he, filter_true_of_mem fun B _ => subset_univ B] at h
  exact h

end GDLModel

/-- Samples exist, so that the statements about them are not vacuous. -/
theorem exists_isGDLSample (M : GDLModel X) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℕ → Ω → History), IsGDLSample M P H := by
  let mS : MeasurableSpace History := ⊤
  have hnn : ∀ h, 0 ≤ M.condLaw h := fun h => by
    unfold AstralProChallenge.GDLModel.condLaw
    split_ifs
    · exact div_nonneg (GDLModel.law_nonneg M h) (GDLModel.survival_pos M).le
    · exact le_rfl
  have hsum : HasSum (fun h => ENNReal.ofReal (M.condLaw h)) 1 := by
    have h := ENNReal.ofReal_tsum_of_nonneg hnn (GDLModel.hasSum_condLaw M).summable
    rw [(GDLModel.hasSum_condLaw M).tsum_eq, ENNReal.ofReal_one] at h
    rw [h]
    exact CompleteLattice.summable.hasSum
  let p : PMF History := ⟨fun h => ENNReal.ofReal (M.condLaw h), hsum⟩
  let μ : Measure History := p.toMeasure
  have hmeas : ∀ g : History, MeasurableSet ({g} : Set History) := fun _ =>
    MeasurableSpace.measurableSet_top
  have hμ : ∀ g, μ {g} = ENNReal.ofReal (M.condLaw g) := fun g => by
    simp only [μ]
    rw [PMF.toMeasure_apply_singleton _ _ (hmeas g)]
    rfl
  -- the coordinates of the product
  have hcyl : ∀ (s : Finset ℕ) (g : ℕ → History),
      (⋂ i ∈ s, (fun ω : ℕ → History => ω i) ⁻¹' {g i}) = Set.pi (↑s) fun i => {g i} := by
    intro s g
    ext ω
    simp [Set.mem_pi]
  have hcoord : ∀ i g, Measure.infinitePi (fun _ : ℕ => μ)
      ((fun ω : ℕ → History => ω i) ⁻¹' {g}) = μ {g} := by
    intro i g
    have := hcyl {i} fun _ => g
    simp only [mem_singleton, Set.iInter_iInter_eq_left] at this
    rw [this, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun j _ => hmeas g), prod_singleton]
  refine ⟨ℕ → History, MeasurableSpace.pi, Measure.infinitePi fun _ => μ, inferInstance,
    fun i ω => ω i, fun i g => (hmeas g).preimage (measurable_pi_apply i), fun s g => ?_,
    fun i g => ?_⟩
  · rw [hcyl, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun i _ => hmeas (g i))]
    exact prod_congr rfl fun i _ => (hcoord i (g i)).symm
  · rw [Measure.real, hcoord, hμ, ENNReal.toReal_ofReal (hnn g)]

end AstralPro
