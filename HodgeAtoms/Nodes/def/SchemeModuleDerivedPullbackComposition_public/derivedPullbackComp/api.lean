module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import all HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- Derived composition is characterized by the comparisons on cochains. -/
@[blueprint "AlgebraicGeometry.Scheme.Modules.derivedPullbackComp_hom_app_counit"]
theorem derivedPullbackComp_hom_app_counit {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (K : CochainComplex Z.Modules ℤ) :
    letI : ∀ {A B : Scheme.{u}} (j : A ⟶ B),
        (Functor.mapHomologicalComplex (pullback j) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := A.Modules)).HasLeftDerivedFunctor
          (HomologicalComplex.quasiIso B.Modules (ComplexShape.up ℤ)) :=
      fun {_ _} j => (hasAbsoluteLeftDerivedPullback j).choose
    (derivedPullbackComp f g).hom.app (DerivedCategory.Q.obj K) ≫ α[f ≫ g].app K =
      (Functor.totalLeftDerived
        (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).map (α[g].app K) ≫
        α[f].app (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (pullbackComp f g)
            (ComplexShape.up ℤ)).hom.app K) := by
  simp [derivedPullbackComp, derivedPullbackCompComparison]

end AlgebraicGeometry.Scheme.Modules
