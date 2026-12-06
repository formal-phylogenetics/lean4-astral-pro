module

public import AstralPro.Algorithm.DP
public import AstralPro.Score.Lemmas
public import Astral.Approach.MQSST

/-!
# Theorem 1: ASTRAL-Pro solves the MLQST problem

Zhang et al. 2020, "ASTRAL-Pro Algorithm", Theorem 1: the dynamic program of ASTRAL with ASTRAL's
weight `W` replaced by `w_pro` solves the MLQST problem exactly when `X = 2^S`; with a set `X` of
bipartitions, it solves the problem restricted to `X` ("Results", "ASTRAL-Pro").

ASTRAL-Pro returns the unrooted tree of a tree that backtracking produces from all the species, under
any rule for breaking ties (`IsProOutput`), as ASTRAL does (`Astral.IsAstralOutput`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An output of ASTRAL-Pro on the gene trees `𝒢` with the bipartitions `𝒳`: the unrooted tree of a
tree that backtracking produces from the recursion with the weight `w_pro` over the allowed clusters
`X*`, for some rule for breaking ties. -/
def IsProOutput {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  ∃ R, IsDPTraceback (wPro 𝒢) (Astral.sides 𝒳) univ R ∧ T = unroot R

/-- ASTRAL-Pro returns `T`: it returns a tree, and every tree it can return is `T`, whatever the rule
for breaking ties. -/
def ProReturns {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  (∃ T', IsProOutput 𝒢 𝒳 T') ∧ ∀ T', IsProOutput 𝒢 𝒳 T' → T' = T

/-- **Theorem 1** (`thm1`). With all the bipartitions of the species (`X = 2^S`), ASTRAL-Pro returns
a tree, and every tree it can return, whatever the rule for breaking ties, is an optimal solution of
the MLQST problem. -/
theorem theorem1 [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged) :
    (∃ T, IsProOutput 𝒢 Astral.allBipartitions T) ∧
      ∀ T, IsProOutput 𝒢 Astral.allBipartitions T → IsMLQSTOptimal 𝒢 T := by
  sorry

/-- **ASTRAL-Pro on a set of bipartitions** (`res:restricted`). If some binary tree draws its
bipartitions from `𝒳`, ASTRAL-Pro returns a tree, and every tree it can return is an optimal solution
of the MLQST problem restricted to `𝒳`. -/
theorem theorem1_restricted {k : ℕ} (𝒢 : Fin k → GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, Astral.IsBipartition b)
    (hfeas : ∃ T, IsBinaryTree T ∧ Astral.DrawsFrom T 𝒳) :
    (∃ T, IsProOutput 𝒢 𝒳 T) ∧ ∀ T, IsProOutput 𝒢 𝒳 T → IsMLQSTOptimalIn 𝒢 𝒳 T := by
  sorry

/-- **Theorem 1, over all trees** (`thm1:all-trees`, Definition 6 read over all unrooted trees). The trees that
ASTRAL-Pro returns with all bipartitions score at least as much as every unrooted tree on the
species, binary or not. -/
theorem theorem1_all_trees [Nonempty X] {k : ℕ} (𝒢 : Fin k → GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) {T : Finset (Finset X)}
    (hT : IsProOutput 𝒢 Astral.allBipartitions T) {T' : Finset (Finset X)} (hT' : IsUnrootedTree T') :
    plScore 𝒢 T' ≤ plScore 𝒢 T := by
  sorry

end AstralPro
