module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import all HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness
import StacksFrontier.CategoryTheory.Functor.Derived.LocalizationLeftKanExtension

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical map from the degreewise pushforward to the right derived pushforward is an
isomorphism at a K-injective complex. -/
theorem isIso_rightDerivedPushforwardUnit_app_of_isKInjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : CochainComplex X.Modules ℤ) [L.IsKInjective] :
    IsIso ((rightDerivedPushforwardUnit f).app L) := by
  have h1 : IsIso
      ((Functor.totalRightDerivedUnit (Stacks.Duality.homotopyPushforward f)
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L)) :=
    Stacks.DerivedFunctor.isIso_totalRightDerivedUnit_app_of_isKInjective
      (Scheme.Modules.pushforward f) L
  exact Stacks.CategoryTheory.Functor.isIso_cochainRightDerivedUnit_app _ _ L

end AlgebraicGeometry.Scheme.Modules
