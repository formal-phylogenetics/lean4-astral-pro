module

public import AstralPro.Algorithm.Theorem1
public import AstralPro.Rooting.Claim1
public import AstralPro.Score.Lemma2

/-!
# The Challenge's definitions agree with the library's

The Challenge (`palomar/AstralPro/Challenge.lean`) restates, in Mathlib's vocabulary, the definitions
that its theorems use (`AstralPro.Defs`, namespace `AstralProChallenge`). The library uses those of
`Phylogenetics` (hierarchies, unrooted trees), of lean4-astral (bipartitions, nodes of unrooted
trees) and its own. They have the same text, so most agree by unfolding; the structures and the
inductive predicate are matched field by field and by induction. The gene trees, the GDL model and
its histories are the Challenge's structures in both. The Challenge's dynamic program is
lean4-phylogenetics's recursion over allowed clusters (`Phylogenetics.clusterValue`,
`Phylogenetics.clusterOptimalSplits`, `Phylogenetics.IsClusterTraceback`).
-/

@[expose] public section

namespace AstralPro.Bridge

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem isHierarchy_iff (H : Finset (Finset X)) :
    AstralProChallenge.IsHierarchy H ↔ Phylogenetics.IsHierarchy H := Iff.rfl

theorem childClusters_eq (H : Finset (Finset X)) (A : Finset X) :
    AstralProChallenge.childClusters H A = Phylogenetics.childClusters H A := rfl

theorem isBinaryHierarchy_iff (H : Finset (Finset X)) :
    AstralProChallenge.IsBinaryHierarchy H ↔ Phylogenetics.IsBinaryHierarchy H := Iff.rfl

theorem lca_eq (H : Finset (Finset X)) (T : Finset X) :
    AstralProChallenge.lca H T = Phylogenetics.lca H T := rfl

theorem unroot_eq (G : Finset (Finset X)) :
    AstralProChallenge.unroot G = Phylogenetics.unroot G := rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) :
    AstralProChallenge.IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T := Iff.rfl

theorem isUnrootedTree_iff (T : Finset (Finset X)) :
    AstralProChallenge.IsUnrootedTree T ↔ Phylogenetics.IsUnrootedTree T := Iff.rfl

theorem isVertexPartition_iff (T P : Finset (Finset X)) :
    AstralProChallenge.IsVertexPartition T P ↔ Phylogenetics.IsVertexPartition T P :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem vertices_eq (T : Finset (Finset X)) :
    AstralProChallenge.vertices T = Astral.vertices T := by
  ext P
  simp only [AstralProChallenge.vertices, Astral.vertices, mem_filter, mem_univ, true_and,
    isVertexPartition_iff]

omit [Fintype X] in
theorem orderings_eq (P : Finset (Finset X)) :
    AstralProChallenge.orderings P = Astral.orderings P := rfl

theorem bipartition_eq (A : Finset X) : AstralProChallenge.bipartition A = Astral.bipartition A :=
  rfl

omit [Fintype X] in
theorem sides_eq (𝒳 : Finset (Finset (Finset X))) :
    AstralProChallenge.sides 𝒳 = Astral.sides 𝒳 := rfl

theorem allBipartitions_eq :
    (AstralProChallenge.allBipartitions : Finset (Finset (Finset X))) = Astral.allBipartitions := rfl

/-! ### Gene trees and the score -/

omit [Fintype X] in
theorem isTagged_iff (G : GeneTree X) : G.IsTagged ↔ AstralProChallenge.GeneTree.IsTagged G :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

omit [Fintype X] in
theorem isSQ_iff (G : GeneTree X) (Q : Finset (Fin G.m)) :
    G.IsSQ Q ↔ AstralProChallenge.GeneTree.IsSQ G Q := Iff.rfl

omit [Fintype X] in
theorem sqs_eq (G : GeneTree X) : G.sqs = AstralProChallenge.GeneTree.sqs G := rfl

omit [Fintype X] [DecidableEq X] in
theorem anchorLCA_eq (G : GeneTree X) (Q : Finset (Fin G.m)) :
    G.anchorLCA Q = AstralProChallenge.GeneTree.anchorLCA G Q := rfl

omit [Fintype X] in
theorem species_eq (G : GeneTree X) (A : Finset (Fin G.m)) :
    G.species A = AstralProChallenge.GeneTree.species G A := rfl

omit [Fintype X] in
theorem equivalent_iff (G : GeneTree X) (Q₁ Q₂ : Finset (Fin G.m)) :
    G.Equivalent Q₁ Q₂ ↔ AstralProChallenge.GeneTree.Equivalent G Q₁ Q₂ := Iff.rfl

omit [Fintype X] in
theorem speciesClusters_eq (G : GeneTree X) (Q : Finset (Fin G.m)) :
    G.speciesClusters Q = AstralProChallenge.GeneTree.speciesClusters G Q := rfl

omit [Fintype X] in
theorem matches_iff (G : GeneTree X) (T : Finset (Finset X)) (Q : Finset (Fin G.m)) :
    G.Matches T Q ↔ AstralProChallenge.GeneTree.Matches G T Q := Iff.rfl

omit [Fintype X] [DecidableEq X] in
theorem internal_eq (G : GeneTree X) : G.internal = AstralProChallenge.GeneTree.internal G := rfl

omit [Fintype X] in
theorem plScore_gene_eq (G : GeneTree X) (T : Finset (Finset X)) :
    G.plScore T = AstralProChallenge.GeneTree.plScore G T := rfl

omit [Fintype X] in
theorem plScore_eq {k : ℕ} (𝒢 : Fin k → GeneTree X) (T : Finset (Finset X)) :
    plScore 𝒢 T = AstralProChallenge.plScore 𝒢 T := rfl

theorem isMLQSTOptimal_iff {k : ℕ} (𝒢 : Fin k → GeneTree X) (T : Finset (Finset X)) :
    IsMLQSTOptimal 𝒢 T ↔ AstralProChallenge.IsMLQSTOptimal 𝒢 T :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

omit [Fintype X] in
theorem wPro_eq {k : ℕ} (𝒢 : Fin k → GeneTree X) (P₁ P₂ P₃ : Finset X) :
    wPro 𝒢 P₁ P₂ P₃ = AstralProChallenge.wPro 𝒢 P₁ P₂ P₃ := rfl

omit [Fintype X] in
theorem wProNode_eq {k : ℕ} (𝒢 : Fin k → GeneTree X) (P : Finset (Finset X)) :
    wProNode 𝒢 P = AstralProChallenge.wProNode 𝒢 P := rfl

omit [Fintype X] [DecidableEq X] in
theorem postBefore_iff (G : GeneTree X) (U V : Finset (Fin G.m)) :
    G.PostBefore U V ↔ AstralProChallenge.GeneTree.PostBefore G U V := Iff.rfl

omit [Fintype X] in
theorem mapsLeft_iff (G : GeneTree X) (w : Finset (Fin G.m)) (P : Finset (Finset X))
    (Q : Finset (Fin G.m)) : G.MapsLeft w P Q ↔ AstralProChallenge.GeneTree.MapsLeft G w P Q :=
  Iff.rfl

theorem mappedSpecies_eq (G : GeneTree X) (w : Finset (Fin G.m)) (P : Finset (Finset X)) :
    AstralProChallenge.GeneTree.mappedSpecies G w P = (univ.filter (G.MapsLeft w P)).image G.species :=
  rfl

theorem isTripartition_iff (P₁ P₂ P₃ : Finset X) :
    AstralProChallenge.IsTripartition P₁ P₂ P₃ ↔ IsTripartition P₁ P₂ P₃ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

omit [Fintype X] in
theorem qiProNode_eq (G : GeneTree X) (P₁ P₂ P₃ : Finset X) (w : Finset (Fin G.m)) :
    G.qiProNode P₁ P₂ P₃ w = AstralProChallenge.GeneTree.qiProNode G P₁ P₂ P₃ w := rfl

/-! ### The dynamic program -/

omit [Fintype X] in
theorem astralSplits_eq (𝒞 : Finset (Finset X)) (C : Finset X) :
    AstralProChallenge.astralSplits 𝒞 C = Phylogenetics.astralSplits 𝒞 C := rfl

theorem dpValue_eq (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    AstralProChallenge.dpValue W 𝒞 C = Phylogenetics.clusterValue W 𝒞 C := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    rw [AstralProChallenge.dpValue, Phylogenetics.clusterValue]
    split_ifs with h1
    · rfl
    · refine Finset.sup_congr rfl fun A _ => ?_
      rw [ih _ (hn ▸ Phylogenetics.card_lt_of_mem_astralSplits A.2) _ rfl,
        ih _ (hn ▸ Phylogenetics.card_sdiff_lt_of_mem_astralSplits A.2) _ rfl]

theorem dpOptimalSplits_eq (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X))
    (C : Finset X) :
    AstralProChallenge.dpOptimalSplits W 𝒞 C = Phylogenetics.clusterOptimalSplits W 𝒞 C := by
  simp only [AstralProChallenge.dpOptimalSplits, Phylogenetics.clusterOptimalSplits, dpValue_eq,
    astralSplits_eq]

theorem isDPTraceback_iff (W : Finset X → Finset X → Finset X → ℝ) (𝒞 : Finset (Finset X))
    (C : Finset X) (R : Finset (Finset X)) :
    AstralProChallenge.IsDPTraceback W 𝒞 C R ↔ Phylogenetics.IsClusterTraceback W 𝒞 C R := by
  constructor
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node (by rwa [← dpOptimalSplits_eq]) ih₁ ih₂
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node (by rwa [dpOptimalSplits_eq]) ih₁ ih₂

theorem isProOutput_iff {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : AstralProChallenge.IsProOutput 𝒢 𝒳 T ↔ IsProOutput 𝒢 𝒳 T := by
  simp only [AstralProChallenge.IsProOutput, IsProOutput, isDPTraceback_iff, sides_eq, unroot_eq]
  rfl

theorem proReturns_iff {k : ℕ} (𝒢 : Fin k → GeneTree X) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : AstralProChallenge.ProReturns 𝒢 𝒳 T ↔ ProReturns 𝒢 𝒳 T := by
  simp only [AstralProChallenge.ProReturns, ProReturns, isProOutput_iff]

/-! ### Rerooting -/

omit [Fintype X] [DecidableEq X] in
theorem reroot_eq (G : GeneTree X) (C : Finset (Fin G.m)) :
    AstralProChallenge.GeneTree.reroot G C = G.reroot C := rfl

end AstralPro.Bridge
