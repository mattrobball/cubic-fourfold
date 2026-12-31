module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumSeries
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumComplex
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- On constant-rank modules, a power sum commutes with every Chern polynomial class: both are
in the commutative ring of Chern classes. -/
theorem commute_powerSumTotal_chernPolynomialClassOfRank
    (E F : X.Modules) (r s : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F s]
    (pp : ℕ) (Q : AlgebraicGeometry.ChernPolynomial) :
    Commute (powerSumTotal C sX E r pp) (chernPolynomialClassOfRank C sX F s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [show (MvPolynomial.C a : AlgebraicGeometry.ChernPolynomial) =
        ((a : ℤ) : AlgebraicGeometry.ChernPolynomial) by simp, map_intCast]
    exact Commute.intCast_right
  | add P Q hP hQ =>
    rw [map_add]
    exact Commute.add_right hP hQ
  | mul_X Q o hQ =>
    have hX : chernPolynomialClassOfRank C sX F s (MvPolynomial.X o) =
        chernVariableOfRank C sX F s o :=
      commEval_X _ o
    rw [map_mul, hX]
    refine Commute.mul_right hQ ?_
    rcases o with _ | j
    · show Commute _ ((s : ℤ) • (1 : TotalChowClass C sX))
      rw [zsmul_one]
      exact Commute.intCast_right
    · show Commute _ (TotalChowClass.homComponent (↑j) (totalChern C sX F s))
      by_cases hpp : pp = 0
      · subst hpp
        rw [powerSumTotal_zero]
        exact Nat.cast_commute _ _
      · rw [powerSumTotal_of_ne_zero C sX E r hpp]
        change Commute
          ((AlgebraicGeometry.powerSumEval (chernSeq C sX E r) pp : chernRing C sX) :
            TotalChowClass C sX)
          ((chernSeq C sX F s (↑j) : chernRing C sX) : TotalChowClass C sX)
        exact congrArg (fun z : chernRing C sX => (z : TotalChowClass C sX)) (mul_comm _ _)

/-- The power sum of one finite locally free module commutes with every Chern polynomial class
of another: check on the pieces where both ranks are constant. -/
theorem commute_powerSumOfFiniteLocallyFree_chernPolynomialClass
    (E F : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F]
    (pp : ℕ) (Q : AlgebraicGeometry.ChernPolynomial) :
    Commute (powerSumOfFiniteLocallyFree C sX E pp) (chernPolynomialClass C sX F Q) := by
  change _ * _ = _ * _
  refine TotalChowClass.eq_of_res_eq_of_constantRank₂ C sX E F
    fun {T sT _} g _ hs r s hr hs' => ?_
  have := hr
  have := hs'
  rw [map_mul, map_mul, res_powerSumOfFiniteLocallyFree_of_rank C sX E g hs r,
    res_chernPolynomialClass_of_rank C sX F g hs s]
  exact (commute_powerSumTotal_chernPolynomialClassOfRank C sT _ _ r s pp Q).eq

end HodgeAtoms.SchemeGRR
