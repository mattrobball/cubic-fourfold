module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedBaseChangeGlobal

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- The base-change map of derived direct images along an open immersion is an isomorphism, for every
morphism of schemes and every object of the derived category. -/
theorem isIso_derivedPushforwardBaseChange_of_isOpenImmersion {C P Y X : Scheme.{u}} (i : C ⟶ P)
    (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C) [IsOpenImmersion a] (sq : IsPullback k i' i a)
    (K : DerivedCategory C.Modules) :
    IsIso ((derivedPushforwardBaseChange i i' a k ⟨sq.w⟩).app K) :=
  schemeDerivedPushforwardBaseChange_isIso_of_stacks i a k i' sq.w K
    (Stacks.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersion k i' i a sq K)

end HodgeAtoms
