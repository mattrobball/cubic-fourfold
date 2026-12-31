module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

universe u

/-- The bundle of a descended moving bundle has the degree-zero term of the moving complex as its
dual coefficient. -/
theorem isDescendedMovingCoefficient_bundle {k : Type u} [Field k] {D : TorusObstructionFixedData k}
    (R : MovingBundleResolution D)
    (B : DescendedConormalBundle D.inclusion.stack D.inclusion.isDM D.ambient D.inclusion.equivariant
      (R.moving.bundles.complex.X 0) (R.moving.bundles.lin 0).lin (descendedMovingDifferential R)) :
    IsDescendedMovingCoefficient R 0 B.bundle :=
  ⟨B.identification, B.linearization⟩

end HodgeAtoms
