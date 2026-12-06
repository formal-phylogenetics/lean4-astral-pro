module

public import Astral.Approach.NPHard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# MQSST is NP-hard on binary gene trees

M. Lafond, C. Scornavacca, *On the Weighted Quartet Consensus problem*, Theor. Comput. Sci. 769
(2019), Theorem 1: the problem of a species tree that shares the most quartets with a set of gene
trees (MQSST, ASTRAL's problem, Mirarab et al. 2014) is NP-hard, for input trees that are all
binary ("we will focus on the particular case where the input trees are all binary"). Their
reduction is from Cyclic Ordering, which Galil and Megiddo (1977) proved NP-complete. The decision
version of the problem is `Astral.mqsst`, on instances given as data: the number of species, the
gene trees, each the list of the sides of its splits, and a threshold.

ASTRAL's formalization, lean4-astral, formalizes Lafond and Scornavacca's construction and proves
the theorem (`Astral.mqsst_npHard`). The statement here is the one that ASTRAL-Pro's reduction of
MQSST to MLQST uses: the gene trees of the instances that the construction builds are binary trees
on at least two species, and the construction runs in polynomial time with the number of species
and the sides of the gene trees written in unary.
-/

@[expose] public noncomputable section

namespace External.LafondScornavacca2019

open Astral Phylogenetics Cslib Cslib.Complexity Turing.MultiTapeTM

/-- The encoding of an instance of MQSST with the number of species and the species of the sides in
unary, and the threshold in binary. -/
def encMQSSTUnary : MQSSTInstance ↪ List Bool :=
  encProd encUnary (encProd (encList (encList (encList encUnary))) encNat)

/-- Lafond and Scornavacca's construction runs in polynomial time with the number of species and
the sides of the gene trees written in unary. -/
theorem computableInPolyTime_toInstance_unary :
    ComputableInPolyTime toInstance CyclicOrdering.encInstance encMQSSTUnary := by
  have hs : ComputableInPolyTime
      (fun C : List (ℕ × ℕ × ℕ) => 3 * C.length + (numN C.length + numN C.length))
      CyclicOrdering.encInstance encUnary :=
    ComputableInPolyTime.unary_add' (computableInPolyTime_const_mul_length 3)
      (ComputableInPolyTime.unary_add' computableInPolyTime_numN computableInPolyTime_numN)
  unfold toInstance
  exact ComputableInPolyTime.ite' computableInPolyTime_distinctB
    (hs.prod (computableInPolyTime_geneListUnary.prod
      (computableInPolyTime_thresholdNat.comp computableInPolyTime_length)))
    (ComputableInPolyTime.const _)

/-- The gene trees of Lafond and Scornavacca's construction are binary trees on at least two
species. -/
theorem isBinaryTree_toInstance (C : List (ℕ × ℕ × ℕ)) :
    ∀ t ∈ (toInstance C).2.1, 2 ≤ (toInstance C).1 ∧ IsBinaryTree (treeOf (toInstance C).1 t) := by
  by_cases h : distinctB C
  · have e : toInstance C = (3 * C.length + (numN C.length + numN C.length), geneListUnary C,
        thresholdNat C.length) := by simp [toInstance, h]
    rw [e]
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    have hN : 1 ≤ numN C.length := Nat.succ_pos _
    refine ⟨by omega, ?_⟩
    rw [treeOf_geneListUnary C hi]
    exact isBinaryTree_relabel _ (isBinaryTree_geneTrees (Nat.succ_pos _) _ _)
  · have e : toInstance C = (0, [], 1) := by simp [toInstance, h]
    rw [e]
    simp

/-- **MQSST is NP-hard on binary gene trees** (`lafond2019:thm:np-hard`, Lafond and Scornavacca
2019, Theorem 1). An NP-hard problem reduces in polynomial time to the decision version of MQSST by a
map whose instances have binary gene trees on at least two species, with the number of species and
the sides of the gene trees written in unary. The problem is Cyclic Ordering, NP-complete (Galil,
Megiddo 1977), and the map is Lafond and Scornavacca's construction. -/
theorem mqsst_npHard_binary :
    ∃ (α : Type) (encA : α ↪ List Bool) (A : Set α), NPHard encA A ∧
      ∃ f : α → MQSSTInstance, ComputableInPolyTime f encA encMQSSTUnary ∧
        (∀ a, a ∈ A ↔ f a ∈ mqsst) ∧
        ∀ a, ∀ t ∈ (f a).2.1, 2 ≤ (f a).1 ∧ IsBinaryTree (treeOf (f a).1 t) :=
  ⟨_, CyclicOrdering.encInstance, CyclicOrdering.problem,
    External.GalilMegiddo1977.cyclicOrdering_npComplete.2, toInstance,
    computableInPolyTime_toInstance_unary, fun C => (mem_mqsst_toInstance_iff C).symm,
    isBinaryTree_toInstance⟩

end External.LafondScornavacca2019
