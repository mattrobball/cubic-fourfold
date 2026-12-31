module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TransferInstance

namespace HodgeAtoms

universe u

public noncomputable section

/-- Coordinates of an equivariant numerical curve class of the master space. -/
@[ext]
structure MasterCurveCoordinate (N1 : Type u) : Type u where
  /-- Numerical curve class on the original variety. -/
  curveDegree : N1
  /-- Intersection with the infinity divisor. -/
  infinityDegree : ℤ
  /-- Negative intersection with the exceptional divisor. -/
  exceptionalDegree : ℤ
  /-- Cocharacter of the equivariant curve class. -/
  cocharacter : ℤ

private def masterCurveCoordinateProductEquiv (N1 : Type u) :
    MasterCurveCoordinate N1 ≃ N1 × ℤ × ℤ × ℤ where
  toFun β := (β.curveDegree, β.infinityDegree, β.exceptionalDegree, β.cocharacter)
  invFun p := MasterCurveCoordinate.mk p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv β := by cases β; rfl
  right_inv p := by cases p; rfl

/-- Master curve coordinates form an additive commutative group under componentwise addition. -/
@[no_expose]
instance MasterCurveCoordinate.instAddCommGroup {N1 : Type u} [AddCommGroup N1] :
    AddCommGroup (MasterCurveCoordinate N1) := by
  exact (masterCurveCoordinateProductEquiv N1).addCommGroup

/-- The master curve coordinates as a product of the numerical curve group and three integers. -/
def MasterCurveCoordinate.prodAddEquiv (N1 : Type u) [AddCommGroup N1] :
    MasterCurveCoordinate N1 ≃+ N1 × ℤ × ℤ × ℤ := by
  exact (masterCurveCoordinateProductEquiv N1).addEquiv

/-- The product comparison reads the four named coordinates in order. -/
@[simp] theorem MasterCurveCoordinate.prodAddEquiv_apply {N1 : Type u} [AddCommGroup N1]
    (β : MasterCurveCoordinate N1) :
    prodAddEquiv N1 β = (β.curveDegree, β.infinityDegree, β.exceptionalDegree, β.cocharacter) := by
  rfl

end

end HodgeAtoms
