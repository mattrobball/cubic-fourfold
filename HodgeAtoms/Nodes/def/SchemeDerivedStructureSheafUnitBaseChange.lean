module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnitBaseChange.unit_mate
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedStructureSheafUnit_apply
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnitBaseChange.remaining

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- The derived base-change comparison identifies the pulled-back structure-sheaf
unit with that of the bottom adjunction under the canonical identifications. -/
@[blueprint "scheme_derived_structure_sheaf_unit_base_change"]
theorem derivedStructureSheafUnit_baseChange {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (comm : CommSq g' f' f g) :
    L[g].map (derivedStructureSheafUnit f) ≫
        (derivedPushforwardBaseChange f f' g g' comm).app (derivedStructureSheaf X) ≫
        R[f'].map (derivedPullbackStructureSheafIso g').hom =
      (derivedPullbackStructureSheafIso g).hom ≫ derivedStructureSheafUnit f' := by
  rw [derivedStructureSheafUnit_apply, derivedStructureSheafUnit_apply]
  exact derivedStructureSheafUnit_baseChange_remaining f f' g g' comm
    (derivedStructureSheafUnit_baseChange_unit_mate f f' g g' comm (derivedStructureSheaf Y))

end AlgebraicGeometry.Scheme.Modules
