module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FieldBaseChangeChow

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The degree zero part of the multiplicative class attached to a power series with constant term
one is the identity. -/
@[blueprint "scheme_grr.total_cap_zero"]
theorem totalCap_chernEval_zero (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (E : X.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] (r : ℕ)
    (Q : PowerSeries ℚ) (hQ : PowerSeries.constantCoeff Q = 1) :
    totalCap C sX 0 (chernEval C sX E (Q.multiplicativeSequence r 0)) = 1 := by
  have hP : Q.multiplicativeSequence r 0 = 1 := by
    rw [PowerSeries.multiplicativeSequence_zero_right, hQ]
    simp
  have hchern : chernEval C sX E (Q.multiplicativeSequence r 0) =
      (1 : ℚ) ⊗ₜ[ℤ] (1 : TotalChowClass C sX) := by
    rw [hP, chernEval_eq]
    simp
  rw [hchern, totalCap_tmul]
  show rationalChowCap C (gysinSystemOfInvertible C) sX ((0 : ℕ) : ℤ)
      ((1 : ℚ) ⊗ₜ[ℤ] (1 : TotalChowClass C sX) 0) = 1
  exact Stacks.WeilDeRham.rationalChowCap_one_zero C sX

end HodgeAtoms.SchemeGRR
