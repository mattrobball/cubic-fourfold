module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_components

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

/-- Components of the derived comparison of inverse images. -/
theorem nativeZariskiDerivedPullbackComparison_app {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory S.Modules) :
    (nativeZariskiDerivedPullbackComparison f).app K =
      (ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
          ((nativeZariskiDerivedLift S).map ((Scheme.Modules.derivedAdjunction f).unit.app K)) ≫
        (ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
          ((nativeZariskiDerivedPushforwardComparison f).app (L[f].obj K)) ≫
        (derivedPullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u,u+1} f)).derivedAdj.counit.app
          ((nativeZariskiDerivedLift X).obj (L[f].obj K)) := by
  exact mateEquiv_symm_app_eq (Scheme.Modules.derivedAdjunction f)
    (derivedPullbackDirectImageAdjunction _ _
      (zariskiLiftedRingedToposMorphism.{u,u+1} f)).derivedAdj
    (TwoSquare.mk _ _ _ _ (nativeZariskiDerivedPushforwardComparison f)) K

end HodgeAtoms.SchemeEtaleZariski
