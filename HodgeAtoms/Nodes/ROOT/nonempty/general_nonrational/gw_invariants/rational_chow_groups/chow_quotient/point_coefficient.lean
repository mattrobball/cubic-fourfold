module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_cycles
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

open TauCeti.AlgebraicGeometry TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Evaluation of a rationalized integral cycle at a stack point. -/
@[blueprint "stack_rational_cycle_point_coefficient"]
noncomputable def rationalCyclePointCoefficient {X : StackInGroupoids.{u}} {k : ℤ}
    (η : StackPoints X) : (ℚ ⊗[ℤ] cyclesOfDimension X k) →ₗ[ℚ] ℚ :=
  let integralEvaluation : cyclesOfDimension X k →ₗ[ℤ] ℤ :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun α => α.1 η
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  (AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap.comp (integralEvaluation.baseChange ℚ)


end HodgeAtoms.Stack
