module

public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
import all HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `bundleSectionSheaf`. -/
theorem bundleSectionSheaf_def (X : StackInGroupoids.{u}) (E : StackFiniteLocallyFreeModule X) :
    bundleSectionSheaf X E = (SheafOfModules.toSheaf _).obj E.carrier := by
  rfl

/-- The underlying presheaf of `bundleSectionSheaf X E` is `E.carrier.val.presheaf`. -/
@[simp]
theorem bundleSectionSheaf_obj (X : StackInGroupoids.{u}) (E : StackFiniteLocallyFreeModule X) :
    (bundleSectionSheaf X E).obj = E.carrier.val.presheaf := by
  rfl

end HodgeAtoms.Stack
