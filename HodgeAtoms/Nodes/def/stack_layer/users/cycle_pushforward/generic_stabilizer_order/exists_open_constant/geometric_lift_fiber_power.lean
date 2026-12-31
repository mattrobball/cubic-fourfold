module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The recursively formed `m`-fold fiber product of `p`, regarded as an object over `T`.
The zero-fold fiber product is the terminal object of `Over T`. -/
@[blueprint "geometric_lift_fiber_power"]
noncomputable def geometricLiftFiberPower {I T : Scheme.{u}} (p : I ⟶ T) : ℕ → Over T := by
  letI : Limits.HasBinaryProducts (Over T) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  exact fun n => Nat.rec (Over.mk (𝟙 T)) (fun _ X => Limits.prod X (Over.mk p)) n

@[simp]
theorem geometricLiftFiberPower_zero {I T : Scheme.{u}} (p : I ⟶ T) :
    geometricLiftFiberPower p 0 = Over.mk (𝟙 T) := by
  letI : Limits.HasBinaryProducts (Over T) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  rfl

@[simp]
theorem geometricLiftFiberPower_succ {I T : Scheme.{u}} (p : I ⟶ T) (n : ℕ) :
    geometricLiftFiberPower p (n + 1) =
      Limits.prod (geometricLiftFiberPower p n) (Over.mk p) := by
  letI : Limits.HasBinaryProducts (Over T) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  rfl

end HodgeAtoms.Stack.IntegralSubstack

end
