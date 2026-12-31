module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]

/-- Homogeneous commuting total classes have commuting rational cap operations in every pair of
component degrees and with every pair of rational coefficients: outside their own degrees the
components vanish, and in their own degrees this is the commutation of the integral caps. -/
theorem commute_rationalChowCap_tmul_of_isHomogeneous_commute
    {a b : TotalChowClass C sX} {da db : ℕ}
    (ha : a.IsHomogeneous da) (hb : b.IsHomogeneous db) (hab : Commute a b)
    (p q : ℕ) (r r' : ℚ) :
    Commute (rationalChowCap C (gysinSystemOfInvertible C) sX p (r ⊗ₜ[ℤ] a p))
      (rationalChowCap C (gysinSystemOfInvertible C) sX q (r' ⊗ₜ[ℤ] b q)) := by
  by_cases hp : p = da
  · by_cases hq : q = db
    · subst hp
      subst hq
      exact commute_rationalChowCap_tmul C _ sX _ _
        (chowCohomologyCap_chowCohomologyCap_heq_of_commute C sX ha hb hab) r r'
    · have hb0 : b q = 0 := hb q hq
      rw [hb0, TensorProduct.tmul_zero, map_zero]
      exact Commute.zero_right _
  · have ha0 : a p = 0 := ha p hp
    rw [ha0, TensorProduct.tmul_zero, map_zero]
    exact Commute.zero_left _

end HodgeAtoms.SchemeGRR
