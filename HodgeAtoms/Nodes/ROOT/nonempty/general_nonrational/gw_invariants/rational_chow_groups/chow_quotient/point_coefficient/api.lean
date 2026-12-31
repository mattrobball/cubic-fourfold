module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient

@[expose] public section

open TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

universe u


@[simp]
theorem rationalCyclePointCoefficient_tmul {X : StackInGroupoids.{u}} {k : ℤ}
    (η : StackPoints X) (q : ℚ) (α : cyclesOfDimension X k) :
    rationalCyclePointCoefficient η (q ⊗ₜ[ℤ] α) = (α.1 η : ℚ) * q := by
  simp [rationalCyclePointCoefficient, zsmul_eq_mul]
  exact Or.inl rfl

end HodgeAtoms.Stack
