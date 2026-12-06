module

public import AstralPro.Rooting.Claim1
public import AstralPro.Algorithm.Theorem1
public import AstralPro.Algorithm.TreeWeight

/-!
# Claim 1 for the classes and for the outputs

The supplement's sketch of proof of Claim 1: "We observe that the equivalence classes of quartets in
all partially-correctly-rooted trees stay the same (although all quartet trees in the same equivalence
class may change from balanced to unbalanced or vice versa), and thus any partially-correct-rooting of
gene trees will result in the same species tree."

* `claim1_classes`: rerooting along speciations keeps the SQs and the equivalence of SQs.
* `outputs_eq_of_plScore_eq`: ASTRAL-Pro's outputs depend only on the per-locus scores of the gene
  trees (both recursions return exactly the optimal trees of the same objective).
* `claim1_outputs`: so rerooting every gene tree along speciations leaves ASTRAL-Pro's outputs
  unchanged.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- **The classes stay the same** (`claim1:classes`, the supplement's sketch of Claim 1). If every
internal node strictly above the cluster `C` is a speciation, the rerooted tree has the same SQs, and
two SQs are equivalent in it exactly when they are equivalent in `G`. -/
theorem GeneTree.claim1_classes {G : GeneTree X} (hG : G.IsTagged) {C : Finset (Fin G.m)}
    (hC : C ∈ G.clusters) (hCu : C ≠ univ) (hpath : ∀ V ∈ G.internal, C ⊂ V → G.spec V = true)
    (Q₁ Q₂ : Finset (Fin G.m)) :
    ((G.reroot C).IsSQ Q₁ ↔ G.IsSQ Q₁) ∧
      (G.IsSQ Q₁ → G.IsSQ Q₂ → ((G.reroot C).Equivalent Q₁ Q₂ ↔ G.Equivalent Q₁ Q₂)) :=
  ⟨GeneTree.root_isSQ_reroot_iff hG hC hCu hpath, fun h₁ h₂ =>
    and_congr_right fun hs => GeneTree.root_anchorLCA_reroot_iff hG hC hCu hpath h₁ h₂ hs⟩

/-- **The outputs depend only on the scores.** For tagged gene trees `𝒢` and `𝒢'` such that every
binary tree has the same per-locus score with respect to both, ASTRAL-Pro returns the same trees on
both, with any bipartitions `𝒳`. -/
theorem outputs_eq_of_plScore_eq {k k' : ℕ} (𝒢 : Fin k → GeneTree X) (𝒢' : Fin k' → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) (h𝒢' : ∀ i, (𝒢' i).IsTagged)
    (h : ∀ T, IsBinaryTree T → plScore 𝒢 T = plScore 𝒢' T) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : IsProOutput 𝒢 𝒳 T ↔ IsProOutput 𝒢' 𝒳 T := by
  -- on a binary rooted tree on all the species, both weights are the common score of its unrooted
  -- tree
  have hw : ∀ R, IsBinaryClusterTree (Astral.sides 𝒳) univ R →
      dpTreeWeight (wPro 𝒢) R = dpTreeWeight (wPro 𝒢') R := fun R hR => by
    rw [root_dpTreeWeight_eq_plScore 𝒢 h𝒢 hR, root_dpTreeWeight_eq_plScore 𝒢' h𝒢' hR,
      h _ hR.isBinaryTree_unroot]
  -- both recursions backtrack exactly to the binary trees of largest weight
  have key : ∀ R, IsDPTraceback (wPro 𝒢) (Astral.sides 𝒳) univ R ↔
      IsDPTraceback (wPro 𝒢') (Astral.sides 𝒳) univ R := by
    intro R
    rw [root_isDPTraceback_iff (root_wPro_comm 𝒢), root_isDPTraceback_iff (root_wPro_comm 𝒢')]
    refine and_congr_right fun hR => forall₂_congr fun R' hR' => ?_
    rw [hw R' hR', hw R hR]
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, (key R).1 hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, (key R).2 hR, rfl⟩

/-- **Partially correct rootings give the same species tree** (`claim1:outputs`, the supplement's
sketch of Claim 1). Rerooting each gene tree on a branch whose upper end and the nodes above it are
speciations leaves ASTRAL-Pro's outputs unchanged. -/
theorem claim1_outputs {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (C : ∀ i, Finset (Fin (𝒢 i).m)) (hC : ∀ i, C i ∈ (𝒢 i).clusters ∧ C i ≠ univ)
    (hpath : ∀ i, ∀ V ∈ (𝒢 i).internal, C i ⊂ V → (𝒢 i).spec V = true)
    (𝒳 : Finset (Finset (Finset X))) (T : Finset (Finset X)) :
    IsProOutput (fun i => (𝒢 i).reroot (C i)) 𝒳 T ↔ IsProOutput 𝒢 𝒳 T := by
  have h1 := fun i => GeneTree.claim1_general (h𝒢 i) (hC i).1 (hC i).2 (hpath i)
  exact outputs_eq_of_plScore_eq _ 𝒢 (fun i => (h1 i).1) h𝒢
    (fun T' _ => sum_congr rfl fun i _ => (h1 i).2 T') 𝒳 T

end AstralPro
