module

public import AstralPro.Score.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhyloAstral.External.SayyariMirarab2016.LocalPP

/-!
# Definition 8: the local posterior probability of a branch

Zhang et al. 2020, "Adopting Local Posterior Probability for A-Pro". For a branch of the species tree
with quadripartition `A|B|C|D` of the species, the quartet counts `z₁`, `z₂`, `z₃` of its three
topologies count the anchor LCAs of the SQs of each topology on species from the four parts, normalized
by `|A||B||C||D|`; the local posterior probability of Sayyari and Mirarab (2016) is computed from
them. This section defines these quantities; the paper states no property of them.

The local posterior probability is that of lean4-phylo-astral
(`External.SayyariMirarab2016.localPP`, Sayyari and Mirarab's Theorem 1), for `z₁ + z₂ + z₃` gene
trees, when the Yule parameter is positive and the counts are nonnegative
(`localPP_eq_sayyariMirarab2016`): the beta function as Euler's integral is Mathlib's
`ProbabilityTheory.beta` for positive arguments (`betaFn_eq_beta`), and so are the regularized
incomplete beta function (`regIncBeta_eq_incBetaReg`) and `h` (`localPPh_eq_sayyariMirarab2016`).
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `|{ψ_G(Q) : α_G(Q) = ab|cd, Q ∈ Σ_G}|`: the anchor LCAs of the SQs of `G` on the species
`a, b, c, d` with the topology `ab|cd`. -/
def GeneTree.anchorCount (G : GeneTree X) (a b c d : X) : ℕ :=
  #((G.sqs.filter fun Q => G.species Q = {a, b, c, d} ∧
    ∃ C ∈ G.clusters, G.species (C ∩ Q) = {a, b} ∨ G.species (C ∩ Q) = {c, d}).image G.anchorLCA)

/-- The quartet count of the topology `(A ∪ B)|(C ∪ D)` around a branch with quadripartition
`A|B|C|D`: `Σ_G Σ_{a ∈ A, b ∈ B, c ∈ C, d ∈ D} |{ψ_G(Q) : α_G(Q) = ab|cd, Q ∈ Σ_G}| / (|A||B||C||D|)`.
-/
def quartetCountAround {k : ℕ} (𝒢 : Fin k → GeneTree X) (A B C D : Finset X) : ℝ :=
  (∑ i, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ((𝒢 i).anchorCount a b c d : ℝ)) /
    (#A * #B * #C * #D)

/-- The beta function `B(x, y) = ∫₀¹ t^{x-1} (1 - t)^{y-1} dt`. -/
def betaFn (x y : ℝ) : ℝ := ∫ t in (0)..1, t ^ (x - 1) * (1 - t) ^ (y - 1)

/-- The regularized incomplete beta function `I_z(x, y)`. -/
def regIncBeta (z x y : ℝ) : ℝ := (∫ t in (0)..z, t ^ (x - 1) * (1 - t) ^ (y - 1)) / betaFn x y

/-- `h(x) = B(x + 1, k' - x + 2λ)(1 - I_{1/3}(x + 1, k' - x + 2λ))`, with `k' = z₁ + z₂ + z₃` and the
Yule prior parameter `λ` (`yule`) (`1/2` by default). -/
def localPPh (yule k' x : ℝ) : ℝ :=
  betaFn (x + 1) (k' - x + 2 * yule) * (1 - regIncBeta (1 / 3) (x + 1) (k' - x + 2 * yule))

/-- **Definition 8** (`def8`). The local posterior probability of a branch with quartet counts
`z₁, z₂, z₃`: `h(z₁) / (h(z₁) + 2^{z₂ - z₁} h(z₂) + 2^{z₃ - z₁} h(z₃))`. -/
def localPP (yule z₁ z₂ z₃ : ℝ) : ℝ :=
  let k' := z₁ + z₂ + z₃
  localPPh yule k' z₁ / (localPPh yule k' z₁ + (2 : ℝ) ^ (z₂ - z₁) * localPPh yule k' z₂ +
    (2 : ℝ) ^ (z₃ - z₁) * localPPh yule k' z₃)

/-- For positive `x` and `y`, the beta function as Euler's integral is Mathlib's
`ProbabilityTheory.beta`, `Γ(x) Γ(y) / Γ(x + y)`. -/
theorem betaFn_eq_beta {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    betaFn x y = ProbabilityTheory.beta x y :=
  (ProbabilityTheory.beta_eq_integral hx hy).symm

/-- For positive `x` and `y`, the regularized incomplete beta function is lean4-phylo-astral's
`External.SayyariMirarab2016.incBetaReg`. -/
theorem regIncBeta_eq_incBetaReg (z : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    regIncBeta z x y = External.SayyariMirarab2016.incBetaReg z x y := by
  rw [regIncBeta, External.SayyariMirarab2016.incBetaReg, betaFn_eq_beta hx hy]

/-- `h(x)` is the function `h` of Sayyari and Mirarab's Theorem 1
(`External.SayyariMirarab2016.localPPh`), for `k'` gene trees, when both arguments of the beta
function are positive. -/
theorem localPPh_eq_sayyariMirarab2016 {yule k' x : ℝ} (h₁ : 0 < x + 1)
    (h₂ : 0 < k' - x + 2 * yule) :
    localPPh yule k' x = External.SayyariMirarab2016.localPPh yule k' x := by
  rw [localPPh, External.SayyariMirarab2016.localPPh, betaFn_eq_beta h₁ h₂,
    regIncBeta_eq_incBetaReg _ h₁ h₂]

/-- **Definition 8 is the local posterior probability of Sayyari and Mirarab (2016)**
(`External.SayyariMirarab2016.localPP`, their eq:ppf), for `z₁ + z₂ + z₃` gene trees, a positive
Yule parameter and nonnegative quartet counts. -/
theorem localPP_eq_sayyariMirarab2016 {yule z₁ z₂ z₃ : ℝ} (hyule : 0 < yule) (h₁ : 0 ≤ z₁)
    (h₂ : 0 ≤ z₂) (h₃ : 0 ≤ z₃) :
    localPP yule z₁ z₂ z₃ = External.SayyariMirarab2016.localPP yule (z₁ + z₂ + z₃) z₁ z₂ z₃ := by
  have e : ∀ x, 0 ≤ x → x ≤ z₁ + z₂ + z₃ →
      localPPh yule (z₁ + z₂ + z₃) x = External.SayyariMirarab2016.localPPh yule (z₁ + z₂ + z₃) x :=
    fun x hx hxk => localPPh_eq_sayyariMirarab2016 (by linarith) (by linarith)
  rw [localPP, External.SayyariMirarab2016.localPP]
  simp only
  rw [e z₁ h₁ (by linarith), e z₂ h₂ (by linarith), e z₃ h₃ (by linarith)]

end AstralPro
