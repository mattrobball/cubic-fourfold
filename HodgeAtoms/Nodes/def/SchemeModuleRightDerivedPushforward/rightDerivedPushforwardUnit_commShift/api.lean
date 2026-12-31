module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.SchemeModuleRightDerivedPushforward.api
import all HodgeAtoms.Nodes.def.SchemeModuleRightDerivedPushforward.api

public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical natural transformation `Q(f_* -) ⟶ Rf_* (Q -)` commutes with the
shift by one on derived categories. -/
theorem rightDerivedPushforwardUnit_commShift {X Y : Scheme.{u}} (f : X ⟶ Y) :
    NatTrans.CommShift (rightDerivedPushforwardUnit f) ℤ := by
  have := rightDerivedPushforward_isRightDerivedFunctor f
  exact Functor.IsRightDerivedFunctor.natTrans_commShift
    (RF := Stacks.Duality.derivedPushforward f)
    (α := rightDerivedPushforwardUnit f)
    (W := HomologicalComplex.quasiIso (Scheme.Modules X) (ComplexShape.up ℤ))
    (A := ℤ)

end AlgebraicGeometry.Scheme.Modules
