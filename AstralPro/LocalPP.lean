module

public import AstralPro.Score.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definition 8: the local posterior probability of a branch

Zhang et al. 2020, "Adopting Local Posterior Probability for A-Pro". For a branch of the species tree
with quadripartition `A|B|C|D` of the species, the quartet counts `z₁`, `z₂`, `z₃` of its three
topologies count the anchor LCAs of the SQs of each topology on species from the four parts, normalized
by `|A||B||C||D|`; the local posterior probability of Sayyari and Mirarab (2016) is computed from
them. This section defines these quantities; the paper states no property of them.
-/

@[expose] public noncomputable section

namespace AstralPro

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `|{w_G(Q) : α_G(Q) = ab|cd, Q ∈ Σ_G}|`: the anchor LCAs of the SQs of `G` on the species
`a, b, c, d` with the topology `ab|cd`. -/
def GeneTree.anchorCount (G : GeneTree X) (a b c d : X) : ℕ :=
  #((G.sqs.filter fun Q => G.species Q = {a, b, c, d} ∧
    ∃ C ∈ G.clusters, G.species (C ∩ Q) = {a, b} ∨ G.species (C ∩ Q) = {c, d}).image G.anchorLCA)

/-- The quartet count of the topology `(A ∪ B)|(C ∪ D)` around a branch with quadripartition
`A|B|C|D`: `Σ_G Σ_{a ∈ A, b ∈ B, c ∈ C, d ∈ D} |{w_G(Q) : α_G(Q) = ab|cd, Q ∈ Σ_G}| / (|A||B||C||D|)`.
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

end AstralPro
