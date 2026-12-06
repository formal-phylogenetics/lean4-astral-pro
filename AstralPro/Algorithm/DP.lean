module

public import Phylogenetics.Tree.AstralDP

/-!
# ASTRAL's dynamic program with any weight of tripartitions

Mirarab et al. 2014, Section 2, recursion (2) of Zhang et al. 2020: for a set `𝒞` of allowed
clusters,
`V(A) = max_{(A', A \ A') ∈ Y} V(A') + V(A \ A') + W(A' | A \ A' | S \ A)`, `V({a}) = 0`,
and backtracking from `V(S)` gives the output tree. Zhang et al. replace ASTRAL's weight `W` by
`w_pro`, which is not a sum of weights of quartet trees, so the recursion is stated here for any
weight `W` of ordered tripartitions, symmetric in its first two parts. `Phylogenetics.astralValue`
is the case `W = tripartitionWeight w`.

The binary rooted trees with clusters in `𝒞` (`Phylogenetics.IsBinaryClusterTree`) and the allowed
splits (`Phylogenetics.astralSplits`) are those of `Phylogenetics.Tree.AstralDP`.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The recursion (2) with the weight `W` of tripartitions. The value `⊥` means that `C` has no
binary tree with clusters in `𝒞`. -/
def dpValue (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    WithBot ℝ :=
  if C.card = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      dpValue W 𝒞 A.1 + dpValue W 𝒞 (C \ A.1) + ((W A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_astralSplits A.2
  · exact card_sdiff_lt_of_mem_astralSplits A.2

/-- The allowed splits of `C` that attain the maximum of the recursion. -/
def dpOptimalSplits (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X))
    (C : Finset X) : Finset (Finset X) :=
  (astralSplits 𝒞 C).filter fun A =>
    dpValue W 𝒞 C = dpValue W 𝒞 A + dpValue W 𝒞 (C \ A) + ((W A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `R` is a tree that backtracking can produce from
`C`. -/
inductive IsDPTraceback (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X)) :
    Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsDPTraceback W 𝒞 {x} {{x}}
  | node {C A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ dpOptimalSplits W 𝒞 C)
      (h₁ : IsDPTraceback W 𝒞 A R₁) (h₂ : IsDPTraceback W 𝒞 (C \ A) R₂) :
      IsDPTraceback W 𝒞 C (insert C (R₁ ∪ R₂))

/-- The weight of the node `U` of a rooted binary tree `R`: `W(A | B | S \ U)` for its two children
`A`, `B`, averaged over their two orders (`0` on a leaf). -/
def dpNodeWeight (W : Finset X → Finset X → Finset X → ℝ) (R : Finset (Finset X)) (U : Finset X) :
    ℝ :=
  (∑ A ∈ childClusters R U, W A (U \ A) Uᶜ) / 2

/-- The total weight of a rooted tree: the sum of the weights of its nodes. -/
def dpTreeWeight (W : Finset X → Finset X → Finset X → ℝ) (R : Finset (Finset X)) : ℝ :=
  ∑ U ∈ R, dpNodeWeight W R U

variable {W : Finset X → Finset X → Finset X → ℝ} {𝒞 : Finset (Finset X)}

/-- **Correctness of the recursion.** For a weight symmetric in its first two parts, the value of `C`
is the largest weight of a binary tree on `C` with clusters in `𝒞`, every tree that backtracking
produces is such a tree attaining it, and one exists when `C` has such a tree. -/
theorem dpValue_spec (hW : ∀ A B C, W A B C = W B A C) {C : Finset X}
    (h : ∃ R, IsBinaryClusterTree 𝒞 C R) :
    (∃ R, IsDPTraceback W 𝒞 C R) ∧
      ∀ R, IsDPTraceback W 𝒞 C R → IsBinaryClusterTree 𝒞 C R ∧
        dpValue W 𝒞 C = ((dpTreeWeight W R : ℝ) : WithBot ℝ) ∧
        ∀ R', IsBinaryClusterTree 𝒞 C R' → dpTreeWeight W R' ≤ dpTreeWeight W R := by
  sorry

/-- Every binary tree on `C` with clusters in `𝒞` whose weight is the value of `C` is a result of
backtracking, under some rule for breaking ties. -/
theorem isDPTraceback_of_eq (hW : ∀ A B C, W A B C = W B A C) {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R)
    (h : dpValue W 𝒞 C = ((dpTreeWeight W R : ℝ) : WithBot ℝ)) : IsDPTraceback W 𝒞 C R := by
  sorry

end AstralPro
