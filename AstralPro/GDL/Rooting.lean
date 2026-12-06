module

public import AstralPro.GDL.Prop3

/-!
# Algorithm 1 can miss the root

Zhang et al. 2020, Discussion: "The algorithm we use is not guaranteed to find the correct tags or
the root under complex scenarios involving gene duplication and subsequent losses." The tags:
`tagging_can_fail` (`AstralPro.GDL.Prop3`). The root: on the species tree `((0, 1), 2)`, a
duplication above the root followed by the loss of species `2` in one copy and of species `0` in the
other gives the gene tree `((a₀, b₁), (b₁', c₂))` rooted at the duplication; rooting it there costs
three events (a duplication whose children have the species `{0, 1}` and `{1, 2}`, neither containing
the other), and rooting it on the pendant edge of `a₀` costs two, so `TAGANDROOT` never returns the
true root.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics
open AstralProChallenge.GDLModel (edgeProb genes events toFin)

/-! ### Probabilities of histories -/

section Probabilities

variable {X : Type*} [Fintype X] [DecidableEq X] (M : GDLModel X)

/-- A lineage that reaches a leaf with no event: probability `e^{-(λ+μ)t}`. -/
private theorem prop3_leaf_pos {A : Finset X} (hA : #A = 1) (t : ℝ) :
    0 < M.edgeProb A t .leaf := by
  simp only [edgeProb, hA, ↓reduceIte]
  exact Real.exp_pos _

/-- A lineage lost on an edge of positive length, at a positive loss rate. -/
private theorem prop3_loss_pos (hloss : 0 < M.lossRate) (A : Finset X) {t : ℝ} (ht : 0 < t) :
    0 < M.edgeProb A t .loss := by
  simp only [edgeProb]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x _ => mul_pos hloss (Real.exp_pos _)) ht

/-- A lineage that reaches an internal node with no event and speciates there: probability
`e^{-(λ+μ)t}` times those of the histories of its two copies. -/
private theorem prop3_spec_eq {A : Finset X} (h2 : 2 ≤ #A) (t : ℝ) (h₁ h₂ : History) :
    M.edgeProb A t (.spec h₁ h₂) = Real.exp (-(M.dupRate + M.lossRate) * t) *
      (M.edgeProb (M.left A) (M.edge (M.left A)) h₁ *
        M.edgeProb (M.right A) (M.edge (M.right A)) h₂) := by
  rw [edgeProb.eq_3, ite_eq_left h2]

/-- A speciation at an internal node, whose two copies have histories of positive probability. -/
private theorem prop3_spec_pos {A : Finset X} (h2 : 2 ≤ #A) (t : ℝ) {h₁ h₂ : History}
    (hp₁ : 0 < M.edgeProb (M.left A) (M.edge (M.left A)) h₁)
    (hp₂ : 0 < M.edgeProb (M.right A) (M.edge (M.right A)) h₂) :
    0 < M.edgeProb A t (.spec h₁ h₂) := by
  rw [prop3_spec_eq M h2]
  exact mul_pos (Real.exp_pos _) (mul_pos hp₁ hp₂)

/-- A duplication on an edge of positive length, at a positive duplication rate, both copies of
which reach its lower end with no event and speciate there. -/
private theorem prop3_dup_spec_pos (hdup : 0 < M.dupRate) {A : Finset X} (h2 : 2 ≤ #A) {t : ℝ}
    (ht : 0 < t) {h₁ h₂ h₃ h₄ : History}
    (ha : 0 < M.edgeProb (M.left A) (M.edge (M.left A)) h₁ *
      M.edgeProb (M.right A) (M.edge (M.right A)) h₂)
    (hb : 0 < M.edgeProb (M.left A) (M.edge (M.left A)) h₃ *
      M.edgeProb (M.right A) (M.edge (M.right A)) h₄) :
    0 < M.edgeProb A t (.dup (.spec h₁ h₂) (.spec h₃ h₄)) := by
  simp only [edgeProb.eq_2, prop3_spec_eq M h2]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x _ => ?_) ht
  exact mul_pos (mul_pos hdup (Real.exp_pos _))
    (mul_pos (mul_pos (Real.exp_pos _) ha) (mul_pos (Real.exp_pos _) hb))

end Probabilities

/-! ### The example -/

/-- The positions `o, …, o + k - 1`, as `GDLModel.events` writes them, form an interval. -/
private theorem prop3_range_map (o k : ℕ) :
    (range k).map (addLeftEmbedding o) = Ico o (o + k) := by
  refine Finset.ext fun i => ?_
  simp only [Finset.mem_map, mem_range, addLeftEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨i - o, by omega, by omega⟩

/-- The species tree `((0, 1), 2)`, with edges of length `1`. -/
private def prop3Tree3 : AstralProChallenge.SpeciesTree (Fin 3) where
  clusters := {univ, {0, 1}, {0}, {1}, {2}}
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length _ := 1
  length_pos _ _ _ := one_pos

/-- The GDL model on `((0, 1), 2)`, with an edge of length `1` above the root and rates `1`. -/
private def prop3Model3 : GDLModel (Fin 3) where
  σ := prop3Tree3
  binary := by
    unfold AstralProChallenge.SpeciesTree.IsBinary
    decide
  left A := if A = univ then {0, 1} else {0}
  left_mem := by
    unfold AstralProChallenge.childClusters
    decide
  top := 1
  top_nonneg := zero_le_one
  dupRate := 1
  lossRate := 1
  dupRate_nonneg := zero_le_one
  lossRate_nonneg := zero_le_one

/-- The gene tree `((g₀, g₁), (g₂, g₃))`, by its clusters. -/
private abbrev prop3Clusters : Finset (Finset (Fin 4)) := {univ, {0}, {1}, {2}, {3}, {0, 1}, {2, 3}}

/-- The species `0, 1, 1, 2` of its genes. -/
private abbrev prop3Species : Fin 4 → Fin 3 := ![0, 1, 1, 2]

/-- **The example on its gene tree.** Rooting the unrooted tree of `((g₀, g₁), (g₂, g₃))` on the
branch above either child of its root gives back the rooted tree, with score `3`; rooting it on the
pendant branch of `g₀` gives the score `2`. -/
private theorem prop3_rooting_concrete :
    ∀ C ∈ childClusters prop3Clusters univ,
      ¬ IsTagAndRootOutput (unroot prop3Clusters) prop3Species C := by
  have hch : childClusters prop3Clusters univ = {{0, 1}, {2, 3}} := by
    unfold childClusters
    decide
  have hroot : ∀ C ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))),
      rerootClusters (unroot prop3Clusters) C = prop3Clusters := by
    unfold rerootClusters unroot
    decide
  have hpend : rerootClusters (unroot prop3Clusters) {0} =
      {univ, {0}, {1}, {2}, {3}, {1, 2, 3}, {2, 3}} := by
    unfold rerootClusters unroot
    decide
  have hbin : IsBinaryHierarchy prop3Clusters := by
    unfold IsBinaryHierarchy IsHierarchy
    decide
  have hbin' : IsBinaryHierarchy ({univ, {0}, {1}, {2}, {3}, {1, 2, 3}, {2, 3}} :
      Finset (Finset (Fin 4))) := by
    unfold IsBinaryHierarchy IsHierarchy
    decide
  have h3 : tagScore prop3Clusters prop3Species univ = 3 := by
    rw [tagScore_univ _ hbin]
    unfold tagCost tagSpec childClusters
    decide
  have h2 : tagScore ({univ, {0}, {1}, {2}, {3}, {1, 2, 3}, {2, 3}} : Finset (Finset (Fin 4)))
      prop3Species univ = 2 := by
    rw [tagScore_univ _ hbin']
    unfold tagCost tagSpec childClusters
    decide
  intro C hC hout
  rw [hch] at hC
  have hle := hout.2 {0} (by unfold unroot; decide)
  rw [hroot C hC, hpend, h3, h2] at hle
  omega

/-- The clusters of the observed gene tree, as `GDLModel.observed` reads them from the events. -/
private theorem prop3_clusters_eq :
    insert univ ((univ.image fun i : Fin 4 => {i}) ∪
      ([toFin 4 (Ico 0 4), toFin 4 (Ico 0 2), toFin 4 (Ico 2 4)]).toFinset) = prop3Clusters := by
  unfold toFin
  decide

/-- The observed gene tree is `((g₀, g₁), (g₂, g₃))` with the species `0, 1, 1, 2`, transported to
the genes `Fin G.m`. -/
private theorem prop3_rooting_tree (G : GeneTree (Fin 3)) (hm : G.m = 4)
    (hcl : G.clusters = insert univ ((univ.image fun i => {i}) ∪
      ([toFin G.m (Ico 0 4), toFin G.m (Ico 0 2), toFin G.m (Ico 2 4)]).toFinset))
    (hlab : ∀ i : Fin G.m, G.label i = ([0, 1, 1, 2] : List (Fin 3)).getD i 0) :
    ∀ C ∈ childClusters G.clusters univ, ¬ IsTagAndRootOutput (unroot G.clusters) G.label C := by
  obtain ⟨m, cl, lab, l, sp⟩ := G
  dsimp only at hm hcl hlab ⊢
  subst hm
  have hcl' : cl = prop3Clusters := hcl.trans prop3_clusters_eq
  have hlab' : lab = prop3Species := funext fun i => by
    rw [hlab]
    fin_cases i <;> rfl
  subst hcl' hlab'
  exact prop3_rooting_concrete

/-- **Rooting can fail** (`disc:root`). A gene family of positive probability under GDL whose correct
root is not a rooting that Algorithm 1 can return: rooting its unrooted gene tree on the branch above
either child of the true root does not minimize the number of duplications and losses.

The species tree `((0, 1), 2)` with edges of length `1`, rates `1`, and the history
`dup (spec (spec leaf leaf) loss) (spec (spec loss leaf) leaf)` on the edge above the root: the
genes `g₀, g₁, g₂, g₃` have the species `0, 1, 1, 2` and the observed tree is
`((g₀, g₁), (g₂, g₃))`. Rooting it on the branch above `{g₀, g₁}` or `{g₂, g₃}` gives it back, with
score `3`; rooting it on the pendant branch of `g₀` gives the score `2`. -/
theorem rooting_can_fail :
    ∃ (M : GDLModel (Fin 3)) (h : History), M.condLaw h ≠ 0 ∧
      ∀ C ∈ childClusters (M.obs h).clusters univ,
        ¬ IsTagAndRootOutput (unroot (M.obs h).clusters) (M.obs h).label C := by
  set M := prop3Model3
  set h₀ : History := .dup (.spec (.spec .leaf .leaf) .loss) (.spec (.spec .loss .leaf) .leaf)
  have hl : M.left univ = {0, 1} := by
    show (if (univ : Finset (Fin 3)) = univ then ({0, 1} : Finset (Fin 3)) else {0}) = {0, 1}
    exact ite_eq_left rfl
  have hr : M.right univ = {2} := by
    simp only [AstralProChallenge.GDLModel.right, hl]
    decide
  have hl₀₁ : M.left {0, 1} = {0} := by
    show (if ({0, 1} : Finset (Fin 3)) = univ then ({0, 1} : Finset (Fin 3)) else {0}) = {0}
    exact ite_eq_right (by decide)
  have hr₀₁ : M.right {0, 1} = {1} := by
    simp only [AstralProChallenge.GDLModel.right, hl₀₁]
    decide
  have hg : M.genes univ h₀ = [0, 1, 1, 2] := by
    simp [h₀, genes, hl, hr, hl₀₁, hr₀₁]
  have hev : M.events univ 0 h₀ =
      [(Ico 0 4, false, Ico 0 2), (Ico 0 2, true, Ico 0 1), (Ico 2 4, true, Ico 2 3)] := by
    simp [h₀, events, genes, hl, hr, hl₀₁, hr₀₁, prop3_range_map]
  -- the probability of the history
  have hedge : ∀ A, M.edge A = 1 := fun A => by
    unfold AstralProChallenge.GDLModel.edge
    split_ifs <;> rfl
  have hdup : 0 < M.dupRate := one_pos
  have hloss : 0 < M.lossRate := one_pos
  have h2 : 2 ≤ #(univ : Finset (Fin 3)) := by decide
  have h2₀₁ : 2 ≤ #({0, 1} : Finset (Fin 3)) := by decide
  have hlaw : M.law h₀ ≠ 0 := by
    refine ne_of_gt (prop3_dup_spec_pos M hdup h2 (one_pos : (0 : ℝ) < 1) ?_ ?_)
    · rw [hl, hr]
      refine mul_pos (prop3_spec_pos M h2₀₁ _ ?_ ?_)
        (prop3_loss_pos M hloss {2} (by rw [hedge]; exact one_pos))
      · exact prop3_leaf_pos M (by rw [hl₀₁]; rfl) _
      · exact prop3_leaf_pos M (by rw [hr₀₁]; rfl) _
    · rw [hl, hr]
      refine mul_pos (prop3_spec_pos M h2₀₁ _ ?_ ?_) (prop3_leaf_pos M (by rfl) _)
      · exact prop3_loss_pos M hloss _ (by rw [hedge]; exact one_pos)
      · exact prop3_leaf_pos M (by rw [hr₀₁]; rfl) _
  have hsurv : M.Survives h₀ := by
    simp [AstralProChallenge.GDLModel.Survives, hg]
  have hcond : M.condLaw h₀ ≠ 0 := by
    simp only [AstralProChallenge.GDLModel.condLaw, hsurv, ↓reduceIte]
    exact div_ne_zero hlaw (GDLModel.survival_pos M).ne'
  -- the observed gene tree
  refine ⟨M, h₀, hcond, prop3_rooting_tree (M.obs h₀) ?_ ?_ ?_⟩
  · show (M.genes univ h₀).length = 4
    rw [hg]
    rfl
  · show insert univ ((univ.image fun i => {i}) ∪
      ((M.events univ 0 h₀).map fun e => toFin (M.genes univ h₀).length e.1).toFinset) = _
    rw [hev]
    rfl
  · intro i
    have key : ∀ (l : List (Fin 3)), l = [0, 1, 1, 2] → ∀ (i : ℕ) (hi : i < l.length),
        l[i] = ([0, 1, 1, 2] : List (Fin 3)).getD i 0 := by
      rintro l rfl i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact key _ hg i i.2

end AstralPro
