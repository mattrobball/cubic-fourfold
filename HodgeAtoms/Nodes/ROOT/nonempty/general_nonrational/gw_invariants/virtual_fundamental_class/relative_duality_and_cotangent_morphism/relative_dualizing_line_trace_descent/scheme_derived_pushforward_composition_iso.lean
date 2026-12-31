module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Unique
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp)
universe u
attribute [local instance] HasDerivedCategory.standard

local instance pushforwardCompositionPullbackHasLeftDerivedFunctor
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

namespace AlgebraicGeometry.Scheme.Modules

/-- The composition isomorphism of derived scheme direct images, obtained from
the canonical composition isomorphism of their left adjoints. -/
@[blueprint "scheme_derived_pushforward_composition_iso", no_expose]
noncomputable def derivedPushforwardCompIso {C P S : Scheme.{u}}
    (f : C ⟶ S) (i : C ⟶ P) (p : P ⟶ S) (h : i ≫ p = f) :
    R[f] ≅ R[i] ⋙ R[p] := by
  let η : L[p] ⋙ L[i] ≅ L[f] :=
    derivedPullbackComp i p ≪≫ eqToIso (congrArg (fun k : C ⟶ S => L[k]) h)
  exact (derivedAdjunction f).rightAdjointUniq
    (((derivedAdjunction p).comp (derivedAdjunction i)).ofNatIsoLeft η)

end AlgebraicGeometry.Scheme.Modules
