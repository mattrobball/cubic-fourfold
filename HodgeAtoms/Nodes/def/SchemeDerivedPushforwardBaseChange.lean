module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

local instance baseChangePullbackHasLeftDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  (hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

variable {X Y X' Y' : Scheme.{u}}
  (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
  (square : CommSq g' f' f g)

/-- For a commutative square with maps `f : X ⟶ Y`, `f' : X' ⟶ Y'`,
`g : Y' ⟶ Y`, and `g' : X' ⟶ X`, the derived pullback comparison. -/
def derivedPullbackSquareIso :
    L[g] ⋙ L[f'] ≅ L[f] ⋙ L[g'] :=
  derivedPullbackComp f' g ≪≫
    eqToIso (congrArg (fun h => L[h]) square.w.symm) ≪≫
    (derivedPullbackComp g' f).symm

/-- The derived direct-image base-change comparison for a commutative square,
formed as the mate of its derived pullback comparison. -/
@[blueprint "scheme_derived_pushforward_base_change"]
def derivedPushforwardBaseChange :
    R[f] ⋙ L[g] ⟶ L[g'] ⋙ R[f'] :=
  mateEquiv (derivedAdjunction f) (derivedAdjunction f')
    (derivedPullbackSquareIso f f' g g' square).hom

end AlgebraicGeometry.Scheme.Modules
