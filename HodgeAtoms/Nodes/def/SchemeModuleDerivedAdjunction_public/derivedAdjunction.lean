module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeModulePullbackDerivation
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.Algebra.Homology.Adjunction
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCateg
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.instHasRightDerivedFunctorHomologicalComplexIntUpDerivedCate
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape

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
attribute [local instance] _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

/- The K-injective derivation supplies the existence instance locally where Mathlib's
total right derived functor is used. The witness is `hasRightDerivedPushforward`. -/
attribute [local instance] _root_.AlgebraicGeometry.Scheme.Modules.instHasRightDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPushforwardQQuasiIso_hodgeAtoms

local notation "L" => Functor.totalLeftDerived (
  F ⋙ DerivedCategory.Q (C := X.Modules)) (DerivedCategory.Q (C := Y.Modules)) W
local notation "R" => Stacks.Duality.derivedPushforward f
local notation "α" => Functor.totalLeftDerivedCounit (
  F ⋙ DerivedCategory.Q (C := X.Modules)) (DerivedCategory.Q (C := Y.Modules)) W
local notation "β" => rightDerivedPushforwardUnit f

/-- The adjunction induced on the total derived functors by the native Zariski module
pullback-pushforward adjunction. -/
@[blueprint "scheme_module_derived_adjunction"]
def derivedAdjunction : L ⊣ R := by
  letI : (L ⋙ R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α R) W :=
    (hasAbsoluteLeftDerivedPullback f).choose_spec.1 R
  letI : (R ⋙ L).IsRightDerivedFunctor
      (Functor.whiskerRight β L ≫ (Functor.associator _ _ _).hom) W :=
    rightDerivedPushforward_comp_isRightDerivedFunctor f L
  letI : Functor.IsRightDerivedFunctor R β W :=
    rightDerivedPushforward_isRightDerivedFunctor f
  exact ((Adjunction.mapHomologicalComplex (pullbackPushforwardAdjunction f)) (ComplexShape.up ℤ)).derived
      W W α β

end AlgebraicGeometry.Scheme.Modules
