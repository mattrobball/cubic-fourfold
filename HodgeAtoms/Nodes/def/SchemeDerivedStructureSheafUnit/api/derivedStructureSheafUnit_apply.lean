module

public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import all HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- The defining formula for the derived structure-sheaf unit. -/
@[blueprint "derived_structure_sheaf_unit_apply"]
theorem derivedStructureSheafUnit_apply {X Y : Scheme.{u}} (f : X ⟶ Y) :
    derivedStructureSheafUnit f =
      (derivedAdjunction f).unit.app (derivedStructureSheaf Y) ≫
        R[f].map (derivedPullbackStructureSheafIso f).hom := rfl

end AlgebraicGeometry.Scheme.Modules
