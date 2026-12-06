module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
public import CslibFrontier.Tactic.PolyTime

/-!
# The rooted gene trees of an instance of MQSST, computed

The map from instances of MQSST to instances of MLQST through which MLQST is NP-hard
(`AstralPro.mlqst_npHard`), and its running time. An instance of MQSST gives the number `n` of
species `0, …, n - 1`, the gene trees, each the list of the sides of its splits, and a threshold
(`Astral.MQSSTInstance`). Each unrooted gene tree becomes a rooted gene tree with one gene in each
species, the gene `j` in the species `j`, rooted on the pendant edge of the species `0`: its clusters
are the sides that avoid `0` and all the species, every one a speciation (`hard_rootData`). The
number of species and the threshold are kept (`hard_conv`).

The rooted gene trees list their genes, one for each species, so the map runs in polynomial time
when the number of species is written in unary (`hard_computableInPolyTime_conv`), as in the
encoding `External.LafondScornavacca2019.encMQSSTUnary`; the output is in the encoding `encMLQST` of MLQST,
in binary.
-/

@[expose] public section

namespace AstralPro

open Cslib Turing.MultiTapeTM

/-- The data of the rooted gene tree of the unrooted gene tree `t` on the species `0, …, n - 1`: the
species `0, …, n - 1` of its genes, its clusters tagged as speciations (the sides of `t` that avoid
`0`, and all the species), and no duplication. -/
def hard_rootData (n : ℕ) (t : List (List ℕ)) : List ℕ × List (List ℕ) × List (List ℕ) :=
  (List.range n, t.filter (fun A => !A.contains 0) ++ [List.range n], [])

/-- The data of the rooted gene tree are computed in polynomial time, in unary. -/
theorem hard_computableInPolyTime_rootData :
    ComputableInPolyTime (fun q : ℕ × List (List ℕ) => hard_rootData q.1 q.2)
      (encProd encUnary (encList (encList encUnary)))
      (encProd (encList encUnary) (encProd (encList (encList encUnary))
        (encList (encList encUnary)))) := by
  unfold hard_rootData
  polytime

/-- The instance of MLQST of an instance of MQSST: the same species and threshold, each gene tree
rooted on the pendant edge of the species `0`. -/
def hard_conv (x : ℕ × List (List (List ℕ)) × ℕ) :
    ℕ × List (List ℕ × List (List ℕ) × List (List ℕ)) × ℕ :=
  (x.1, x.2.1.map (hard_rootData x.1), x.2.2)

/-- The instance of MLQST is computed in polynomial time from an instance of MQSST whose number of
species and sides are written in unary. -/
theorem hard_computableInPolyTime_conv :
    ComputableInPolyTime hard_conv
      (encProd encUnary (encProd (encList (encList (encList encUnary))) encNat))
      (encProd encNat (encProd (encList (encProd (encList encNat)
        (encProd (encList (encList encNat)) (encList (encList encNat))))) encNat)) := by
  have h1 : ComputableInPolyTime (id : List ℕ → List ℕ) (encList encUnary) (encList encNat) := by
    simpa using ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
  have h2 : ComputableInPolyTime (id : List (List ℕ) → List (List ℕ)) (encList (encList encUnary))
      (encList (encList encNat)) := by
    simpa using ComputableInPolyTime.map h1
  have hGT : ComputableInPolyTime (id : List ℕ × List (List ℕ) × List (List ℕ) → _)
      (encProd (encList encUnary) (encProd (encList (encList encUnary))
        (encList (encList encUnary))))
      (encProd (encList encNat) (encProd (encList (encList encNat))
        (encList (encList encNat)))) :=
    (h1.comp (ComputableInPolyTime.fst _ _)).prod
      ((h2.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod
        (h2.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  have hlist := ComputableInPolyTime.mapWithInput
    (encIn := encProd encUnary (encProd (encList (encList (encList encUnary))) encNat))
    (list := fun x : ℕ × List (List (List ℕ)) × ℕ => x.2.1) (f := fun x => hard_rootData x.1)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    (hard_computableInPolyTime_rootData.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
  have hlist' := (ComputableInPolyTime.map hGT).comp hlist
  simp only [Function.comp_def, List.map_id] at hlist'
  unfold hard_conv
  exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)).prod
    (hlist'.prod ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))

end AstralPro
