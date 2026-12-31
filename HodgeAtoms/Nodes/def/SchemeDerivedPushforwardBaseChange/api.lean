module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import all HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Derived direct-image base change is the mate of the derived pullback square. -/
@[blueprint "AlgebraicGeometry.Scheme.Modules.derivedPushforwardBaseChange_eq_mate"]
theorem derivedPushforwardBaseChange_eq_mate {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (square : CommSq g' f' f g) :
    derivedPushforwardBaseChange f f' g g' square =
      mateEquiv (derivedAdjunction f) (derivedAdjunction f')
        (derivedPullbackSquareIso f f' g g' square).hom := by
  rfl

/-- The pullback square factors through pullback along the common composite. -/
@[blueprint "AlgebraicGeometry.Scheme.Modules.derivedPullbackSquareIso_eq_comp"]
theorem derivedPullbackSquareIso_eq_comp {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (square : CommSq g' f' f g) :
    letI : ∀ {A B : Scheme.{u}} (j : A ⟶ B),
        (Functor.mapHomologicalComplex (pullback j) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := A.Modules)).HasLeftDerivedFunctor
          (HomologicalComplex.quasiIso B.Modules (ComplexShape.up ℤ)) :=
      fun {_ _} j => (hasAbsoluteLeftDerivedPullback j).choose
    derivedPullbackSquareIso f f' g g' square =
      derivedPullbackComp f' g ≪≫
        eqToIso (congrArg (fun j : X' ⟶ Y => Functor.totalLeftDerived
          (Functor.mapHomologicalComplex (pullback j) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
          DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))) square.w.symm) ≪≫
        (derivedPullbackComp g' f).symm := by
  rfl

end AlgebraicGeometry.Scheme.Modules
