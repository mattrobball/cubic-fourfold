module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.absolute_right_derived_of_k_injective

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

/-- The lift of native Zariski modules to the larger universe is additive. -/
theorem nativeZariskiModuleLift_additive (X : Scheme.{u}) :
    (nativeZariskiModuleLift X).Additive := (nativeZariskiModuleLift_exact X).1

/-- The lift of native Zariski modules to the larger universe preserves finite limits. -/
theorem nativeZariskiModuleLift_preservesFiniteLimits (X : Scheme.{u}) :
    Limits.PreservesFiniteLimits (nativeZariskiModuleLift X) :=
  (nativeZariskiModuleLift_exact X).2.1

/-- The lift of native Zariski modules to the larger universe preserves finite colimits. -/
theorem nativeZariskiModuleLift_preservesFiniteColimits (X : Scheme.{u}) :
    Limits.PreservesFiniteColimits (nativeZariskiModuleLift X) :=
  (nativeZariskiModuleLift_exact X).2.2

attribute [local instance] nativeZariskiModuleLift_additive
  nativeZariskiModuleLift_preservesFiniteLimits nativeZariskiModuleLift_preservesFiniteColimits

/-- On a complex of native modules the direct-image comparison is computed by the
comparison of the ordinary direct images. -/
theorem nativeZariskiDerivedPushforwardComparison_app_Q {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex X.Modules ℤ) :
    let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
    let G := moduleDirectImage φ
    letI : (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
      (hasRightDerived_of_kInjectiveReplacement φ
        (fun K => unbounded_k_injective_replacement _ _ _ K)).choose_spec
    (nativeZariskiDerivedLift S).map
        ((Scheme.Modules.rightDerivedPushforwardUnit f).app K) ≫
      (nativeZariskiDerivedPushforwardComparison f).app (DerivedCategory.Q.obj K) =
    (nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom.app
        (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (nativeZariskiModuleLift_pushforward f).choose
            (ComplexShape.up ℤ) ≪≫
          (Functor.mapHomologicalComplexCompIso
            (Iso.refl (nativeZariskiModuleLift X ⋙ G)) (ComplexShape.up ℤ)).symm).hom.app K) ≫
      ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app
        (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      (unboundedTotalDirectImage φ).map
        ((nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.app K) := by
  intro φ G
  let : (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    (hasRightDerived_of_kInjectiveReplacement φ
      (fun K => unbounded_k_injective_replacement _ _ _ K)).choose_spec
  have : (Stacks.Duality.derivedPushforward f ⋙ nativeZariskiDerivedLift S).IsRightDerivedFunctor
      (Functor.whiskerRight (Scheme.Modules.rightDerivedPushforwardUnit f)
        (nativeZariskiDerivedLift S) ≫
        (Functor.associator DerivedCategory.Q _ (nativeZariskiDerivedLift S)).hom)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Scheme.Modules.rightDerivedPushforward_comp_isRightDerivedFunctor f _
  have h := (Stacks.Duality.derivedPushforward f ⋙
      nativeZariskiDerivedLift S).rightDerived_fac_app
    (Functor.whiskerRight (Scheme.Modules.rightDerivedPushforwardUnit f)
        (nativeZariskiDerivedLift S) ≫
        (Functor.associator DerivedCategory.Q _ (nativeZariskiDerivedLift S)).hom)
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    (nativeZariskiDerivedLift X ⋙ unboundedTotalDirectImage φ)
    ((Functor.associator _ DerivedCategory.Q (nativeZariskiDerivedLift S)).hom ≫
      Functor.whiskerLeft _ (nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom ≫
      (Functor.associator _ _ DerivedCategory.Q).inv ≫
      Functor.whiskerRight ((Functor.mapHomologicalComplexCompIso
          (nativeZariskiModuleLift_pushforward f).choose (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (nativeZariskiModuleLift X ⋙ G)) (ComplexShape.up ℤ)).symm).hom)
        DerivedCategory.Q ≫
      (Functor.associator _ _ DerivedCategory.Q).hom ≫
      Functor.whiskerLeft _ ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))) ≫
      (Functor.associator _ DerivedCategory.Q (unboundedTotalDirectImage φ)).inv ≫
      Functor.whiskerRight (nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv
        (unboundedTotalDirectImage φ) ≫
      (Functor.associator DerivedCategory.Q (nativeZariskiDerivedLift X)
        (unboundedTotalDirectImage φ)).hom) K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at h
  unfold nativeZariskiDerivedPushforwardComparison
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
  · refine congrArg _ (congrArg _ (congrArg _ ?_))
    exact (Category.id_comp _).trans (Category.comp_id _)


end HodgeAtoms.SchemeEtaleZariski
