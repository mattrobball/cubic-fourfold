module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_components
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

/-- The native-to-étale derived direct-image comparison is the right mate of the
native-to-étale derived pullback comparison. -/
theorem nativeEtaleDerivedPushforwardComparison_eq_mate {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    nativeEtaleDerivedPushforwardComparison f =
      mateEquiv (Scheme.Modules.derivedAdjunction f)
        (derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj
        (nativeEtaleDerivedPullbackComparison f) := by
  intro hX hS φ
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
  let adj₁ := Scheme.Modules.derivedAdjunction f
  let adj₂ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
  let adj₃ := (derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj
  let εS := etaleZariskiRingedToposMorphism S
  let εX := etaleZariskiRingedToposMorphism X
  have hZ : mateEquiv adj₁ adj₂ (nativeZariskiDerivedPullbackComparison f) =
      nativeZariskiDerivedPushforwardComparison f := by
    have hEq : nativeZariskiDerivedPullbackComparison f =
        (mateEquiv adj₁ adj₂).symm (nativeZariskiDerivedPushforwardComparison f) := by
      ext K
      exact (nativeZariskiDerivedPullbackComparison_app f K).trans
        (mateEquiv_symm_app_eq adj₁ adj₂
          (TwoSquare.mk _ _ _ _ (nativeZariskiDerivedPushforwardComparison f)) K).symm
    rw [hEq, Equiv.apply_symm_apply]
  have hPaste := Stacks.AlgebraicGeometry.mateEquiv_vpaste adj₁ adj₂ adj₃
    (nativeZariskiDerivedPullbackComparison f)
    (schemeEtaleZariskiDerivedPullbackComparison f).inv
    (𝟙 (nativeZariskiDerivedLift S ⋙ ringedToposTotalLeftPullback _ _ εS))
    (𝟙 (nativeZariskiDerivedLift X ⋙ ringedToposTotalLeftPullback _ _ εX))
  haveI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let Lf := Functor.totalLeftDerived
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules))
    DerivedCategory.Q (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))
  have hPull :
      (Functor.whiskerRight
          (𝟙 (nativeZariskiDerivedLift S ⋙ ringedToposTotalLeftPullback _ _ εS))
          (ringedToposTotalLeftPullback _ _ φ) ≫
        ((Functor.whiskerLeft (nativeZariskiDerivedLift S)
            (schemeEtaleZariskiDerivedPullbackComparison f).inv ≫
          Functor.whiskerRight (nativeZariskiDerivedPullbackComparison f)
            (ringedToposTotalLeftPullback _ _ εX)) ≫
          Functor.whiskerLeft Lf
            (𝟙 (nativeZariskiDerivedLift X ⋙ ringedToposTotalLeftPullback _ _ εX)))) =
        nativeEtaleDerivedPullbackComparison f := by
    ext K
    rw [nativeEtaleDerivedPullbackComparison_app f K]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      NatTrans.id_app, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.comp_id]
  rw [hPull] at hPaste
  refine Eq.trans ?_ hPaste.symm
  ext K
  dsimp only [nativeEtaleDerivedPushforwardComparison,
    schemeEtaleZariskiDerivedDirectImageComparison]
  rw [hZ]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id,
    Category.id_comp, Category.comp_id]

end HodgeAtoms.SchemeEtaleZariski
