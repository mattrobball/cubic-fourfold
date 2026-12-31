module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison
public import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local instance nativePullbackHasLeftDerivedFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The inverse mate identifies coefficient lift followed by derived pullback along
the lifted Zariski ringed-topos morphism with native derived pullback followed by
coefficient lift. Its input is the comparison from native derived direct image
followed by coefficient lift to coefficient lift followed by lifted derived
direct image. -/
@[blueprint "native_zariski_derived_pullback_comparison", no_expose]
noncomputable def nativeZariskiDerivedPullbackComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
    nativeZariskiDerivedLift S ⋙ ringedToposTotalLeftPullback _ _ φ ⟶
      L[f] ⋙ nativeZariskiDerivedLift X := by
  intro φ
  exact (mateEquiv (Scheme.Modules.derivedAdjunction f)
    (derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj).symm
      (nativeZariskiDerivedPushforwardComparison f)

end HodgeAtoms.SchemeEtaleZariski
