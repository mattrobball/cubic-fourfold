module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Composition of scheme morphisms commutes with the induced continuous maps on
complex points: `(f ≫ g)_* = g_* ∘ f_*` on `ComplexPoint`s. This is the point-level
counterpart of `Category.comp` and the tool for factoring continuous point maps through
scheme factorizations (zero slice, strict transform, center component). -/
theorem Point_continuousMap_comp {X Y Z : Over (Spec (CommRingCat.of ℂ))}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    AlgebraicGeometry.Point.continuousMap (f ≫ g) =
      (AlgebraicGeometry.Point.continuousMap g).comp (AlgebraicGeometry.Point.continuousMap f) := by
  ext z
  rfl

end HodgeAtoms
