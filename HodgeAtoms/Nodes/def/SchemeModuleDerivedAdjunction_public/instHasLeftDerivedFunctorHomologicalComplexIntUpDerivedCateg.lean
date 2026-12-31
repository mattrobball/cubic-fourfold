module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».SchemeModulePullbackDerivation
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.Algebra.Homology.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local notation "W" => HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)
local notation "F" => Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ)
local notation "G" => Functor.mapHomologicalComplex (pushforward f) (ComplexShape.up ℤ)


/- The absolute left derivation supplies the existence instance locally where Mathlib's total
derived functor is used. The witness is already recorded by `scheme_module_pullback_derivation`. -/
local instance : (F ⋙ DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor W :=
  (hasAbsoluteLeftDerivedPullback f).choose

/- The K-injective derivation supplies the existence instance locally where Mathlib's
total right derived functor is used. The witness is `hasRightDerivedPushforward`. -/



end AlgebraicGeometry.Scheme.Modules
