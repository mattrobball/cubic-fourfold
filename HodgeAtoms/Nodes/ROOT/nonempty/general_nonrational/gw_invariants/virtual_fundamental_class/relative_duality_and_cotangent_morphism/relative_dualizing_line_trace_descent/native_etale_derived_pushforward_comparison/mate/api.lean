module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pushforward_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import Mathlib.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The native-to-étale comparison of derived direct images is computed on components by
the native Zariski comparison followed by the change-of-topology comparison. -/
@[blueprint "native_etale_derived_pushforward_comparison_app"]
theorem nativeEtaleDerivedPushforwardComparison_app {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory X.Modules) :
    (nativeEtaleDerivedPushforwardComparison f).app K =
      (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism S)).map
          ((nativeZariskiDerivedPushforwardComparison f).app K) ≫
        (schemeEtaleZariskiDerivedDirectImageComparison f).app
          ((nativeZariskiDerivedLift X).obj K) := by
  unfold nativeEtaleDerivedPushforwardComparison
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]

/-- The counit-mate equation for the native Zariski comparison of derived direct images. -/
@[blueprint "native_zariski_derived_pushforward_comparison_mate_counit"]
theorem nativeZariskiDerivedPushforwardComparison_mate_counit {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory X.Modules) :
    let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
    (ringedToposTotalLeftPullback _ _ φ).map
        ((nativeZariskiDerivedPushforwardComparison f).app K) ≫
      (derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj.counit.app
        ((nativeZariskiDerivedLift X).obj K) =
      (nativeZariskiDerivedPullbackComparison f).app
        ((Stacks.Duality.derivedPushforward f).obj K) ≫
        (nativeZariskiDerivedLift X).map ((Scheme.Modules.derivedAdjunction f).counit.app K) := by
  dsimp only
  let adj₁ := Scheme.Modules.derivedAdjunction f
  let adj₂ := (derivedPullbackDirectImageAdjunction _ _
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).derivedAdj
  let zPush := nativeZariskiDerivedPushforwardComparison f
  let Lf := ringedToposTotalLeftPullback _ _
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  change Lf.map (zPush.app K) ≫
      adj₂.counit.app ((nativeZariskiDerivedLift X).obj K) =
    (nativeZariskiDerivedPullbackComparison f).app
      ((Stacks.Duality.derivedPushforward f).obj K) ≫
      (nativeZariskiDerivedLift X).map (adj₁.counit.app K)
  have happ : (nativeZariskiDerivedPullbackComparison f).app
      ((Stacks.Duality.derivedPushforward f).obj K) =
    Lf.map
      ((nativeZariskiDerivedLift S).map ((Scheme.Modules.derivedAdjunction f).unit.app
        ((Stacks.Duality.derivedPushforward f).obj K))) ≫
    Lf.map
      (zPush.app ((((Scheme.Modules.pullback f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).obj
        ((Stacks.Duality.derivedPushforward f).obj K))) ≫
    adj₂.counit.app
      ((nativeZariskiDerivedLift X).obj
        ((((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalLeftDerived DerivedCategory.Q
          (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).obj
          ((Stacks.Duality.derivedPushforward f).obj K))) :=
    nativeZariskiDerivedPullbackComparison_app f _
  rw [happ]
  symm
  simp only [Category.assoc]
  have hcn : Lf.map ((unboundedTotalDirectImage
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).map
        ((nativeZariskiDerivedLift X).map (adj₁.counit.app K))) ≫
      adj₂.counit.app ((nativeZariskiDerivedLift X).obj K) =
    adj₂.counit.app
        ((nativeZariskiDerivedLift X).obj
          ((((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q).totalLeftDerived DerivedCategory.Q
            (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).obj
            ((Stacks.Duality.derivedPushforward f).obj K))) ≫
      (nativeZariskiDerivedLift X).map (adj₁.counit.app K) := by
    have h := adj₂.counit.naturality ((nativeZariskiDerivedLift X).map (adj₁.counit.app K))
    simp only [Functor.id_map, Functor.id_obj, Functor.comp_obj, Functor.comp_map] at h
    exact h
  rw [← hcn]
  simp only [← Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  congr 1
  rw [Category.assoc]
  have hnat := zPush.naturality (adj₁.counit.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at hnat
  rw [← hnat]
  rw [← Category.assoc, ← Functor.map_comp]
  rw [adj₁.right_triangle_components]
  simp

/-- The counit-mate equation for the native-to-étale comparison of derived direct images. -/
@[blueprint "native_etale_derived_pushforward_comparison_mate_counit"]
theorem nativeEtaleDerivedPushforwardComparison_mate_counit {X S : Scheme.{u}} (f : X ⟶ S)
    (K : DerivedCategory X.Modules) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    (ringedToposTotalLeftPullback _ _ fE).map
        ((nativeEtaleDerivedPushforwardComparison f).app K) ≫
      (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj.counit.app
        ((ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).obj
          ((nativeZariskiDerivedLift X).obj K)) =
      (nativeEtaleDerivedPullbackComparison f).app
        ((Stacks.Duality.derivedPushforward f).obj K) ≫
        (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism X)).map
          ((nativeZariskiDerivedLift X).map
            ((Scheme.Modules.derivedAdjunction f).counit.app K)) := by
  let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
  let hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
  let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
  let εX := etaleZariskiRingedToposMorphism X
  let LfE := ringedToposTotalLeftPullback _ _ fE
  let LfZ := ringedToposTotalLeftPullback _ _ fZ
  let LεX := ringedToposTotalLeftPullback _ _ εX
  let LεS := ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism S)
  let d := (nativeZariskiDerivedLift X).obj K
  let zPush := nativeZariskiDerivedPushforwardComparison f
  let αinv := (schemeEtaleZariskiDerivedPullbackComparison f).inv
  let cFZ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj.counit
  let cFE := (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj.counit
  let cAdj := (Scheme.Modules.derivedAdjunction f).counit
  change LfE.map ((nativeEtaleDerivedPushforwardComparison f).app K) ≫
      cFE.app (LεX.obj d) =
    (nativeEtaleDerivedPullbackComparison f).app
      ((Stacks.Duality.derivedPushforward f).obj K) ≫
      LεX.map ((nativeZariskiDerivedLift X).map (cAdj.app K))
  have h2 : LfE.map ((schemeEtaleZariskiDerivedDirectImageComparison f).app d) ≫
        cFE.app (LεX.obj d) =
      αinv.app ((unboundedTotalDirectImage fZ).obj d) ≫
        LεX.map (cFZ.app d) := by
    have h := CategoryTheory.mateEquiv_counit
      (adj₁ := (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj)
      (adj₂ := (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj)
      ((schemeEtaleZariskiDerivedPullbackComparison f).inv) d
    exact h
  have hz : LfZ.map (zPush.app K) ≫ cFZ.app d =
      (nativeZariskiDerivedPullbackComparison f).app
        ((Stacks.Duality.derivedPushforward f).obj K) ≫
        (nativeZariskiDerivedLift X).map (cAdj.app K) :=
    nativeZariskiDerivedPushforwardComparison_mate_counit f K
  have hnat : LfE.map (LεS.map (zPush.app K)) ≫
        αinv.app ((unboundedTotalDirectImage fZ).obj d) =
      αinv.app ((nativeZariskiDerivedLift S).obj
          ((Stacks.Duality.derivedPushforward f).obj K)) ≫
        LεX.map (LfZ.map (zPush.app K)) := by
    exact αinv.naturality (zPush.app K)
  calc
    LfE.map ((nativeEtaleDerivedPushforwardComparison f).app K) ≫ cFE.app (LεX.obj d)
        = LfE.map (LεS.map (zPush.app K) ≫
            (schemeEtaleZariskiDerivedDirectImageComparison f).app d) ≫
            cFE.app (LεX.obj d) := by
          rw [nativeEtaleDerivedPushforwardComparison_app]
    _ = LfE.map (LεS.map (zPush.app K)) ≫
          (LfE.map ((schemeEtaleZariskiDerivedDirectImageComparison f).app d) ≫
            cFE.app (LεX.obj d)) := by
          rw [Functor.map_comp, Category.assoc]
    _ = LfE.map (LεS.map (zPush.app K)) ≫
          (αinv.app ((unboundedTotalDirectImage fZ).obj d) ≫ LεX.map (cFZ.app d)) := by
          rw [h2]
    _ = αinv.app ((nativeZariskiDerivedLift S).obj
          ((Stacks.Duality.derivedPushforward f).obj K)) ≫
          LεX.map (LfZ.map (zPush.app K)) ≫ LεX.map (cFZ.app d) := by
          rw [← Category.assoc, hnat, Category.assoc]
    _ = αinv.app ((nativeZariskiDerivedLift S).obj
          ((Stacks.Duality.derivedPushforward f).obj K)) ≫
          LεX.map (LfZ.map (zPush.app K) ≫ cFZ.app d) := by
          rw [← Functor.map_comp]
    _ = αinv.app ((nativeZariskiDerivedLift S).obj
          ((Stacks.Duality.derivedPushforward f).obj K)) ≫
          LεX.map ((nativeZariskiDerivedPullbackComparison f).app
            ((Stacks.Duality.derivedPushforward f).obj K) ≫
            (nativeZariskiDerivedLift X).map (cAdj.app K)) := by
          rw [hz]
    _ = αinv.app ((nativeZariskiDerivedLift S).obj
          ((Stacks.Duality.derivedPushforward f).obj K)) ≫
          LεX.map ((nativeZariskiDerivedPullbackComparison f).app
            ((Stacks.Duality.derivedPushforward f).obj K)) ≫
          LεX.map ((nativeZariskiDerivedLift X).map (cAdj.app K)) := by
          rw [Functor.map_comp]
    _ = (nativeEtaleDerivedPullbackComparison f).app
          ((Stacks.Duality.derivedPushforward f).obj K) ≫
          LεX.map ((nativeZariskiDerivedLift X).map (cAdj.app K)) := by
          rw [nativeEtaleDerivedPullbackComparison_app]
          rw [Category.assoc]

end HodgeAtoms.SchemeEtaleZariski
