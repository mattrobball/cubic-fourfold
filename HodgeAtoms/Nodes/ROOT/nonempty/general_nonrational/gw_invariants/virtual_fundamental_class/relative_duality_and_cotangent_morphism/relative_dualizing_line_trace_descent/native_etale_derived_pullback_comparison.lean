module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Functor (whiskerLeft whiskerRight)
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local instance nativeEtalePullbackHasLeftDerivedFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "J[" X "]" => nativeZariskiDerivedLift X ⋙
  ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)

/-- Compare étale and native derived pullback by composing the
change-of-topology isomorphism with the coefficient-lift mate. -/
@[blueprint "native_etale_derived_pullback_comparison", no_expose]
noncomputable def nativeEtaleDerivedPullbackComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    J[S] ⋙ ringedToposTotalLeftPullback _ _ φ ⟶ L[f] ⋙ J[X] := by
  intro hX hS φ
  exact (Functor.associator _ _ _).hom ≫
    whiskerLeft (nativeZariskiDerivedLift S) (schemeEtaleZariskiDerivedPullbackComparison f).inv ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (nativeZariskiDerivedPullbackComparison f) _ ≫
    (Functor.associator _ _ _).hom

end HodgeAtoms.SchemeEtaleZariski
