module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.derived_mate_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison.mate_components
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import TauCeti.Algebra.Homology.Adjunction

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency false

local notation "cochain" => ComplexShape.up ℤ

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) cochain ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ cochain)

/-- The unit of the derived adjunction of schemes is computed on complexes. -/
private theorem derivedAdjunction_unit_app_Q {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex S.Modules ℤ) :
    (Scheme.Modules.derivedAdjunction f).unit.app (DerivedCategory.Q.obj K) ≫
        (Stacks.Duality.derivedPushforward f).map (α[f].app K) =
      DerivedCategory.Q.map
          (((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
            cochain).unit.app K) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit f).app
          (((Scheme.Modules.pullback f).mapHomologicalComplex cochain).obj K) := by
  have : (L[f] ⋙ Stacks.Duality.derivedPushforward f).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight α[f] (Stacks.Duality.derivedPushforward f))
      (HomologicalComplex.quasiIso _ cochain) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose_spec.1 _
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
    cochain).derivedη_fac_app (HomologicalComplex.quasiIso _ cochain) _ _ K

/-- The lifted comparison of ordinary inverse images is the transpose of the one of
ordinary direct images. -/
private theorem nativeZariskiLift_pullback_app_eq {X S : Scheme.{u}} (f : X ⟶ S)
    (M : S.Modules) :
    (HodgeAtoms.Stack.nativeZariskiLift_pullback f).app M =
      (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
          ((nativeZariskiModuleLift S).map
            ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)) ≫
        (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
          ((nativeZariskiModuleLift_pushforward f).choose.hom.app
            ((Scheme.Modules.pullback f).obj M)) ≫
        (modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u,u+1} f)).counit.app
          ((nativeZariskiModuleLift X).obj ((Scheme.Modules.pullback f).obj M)) := by
  have e : (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (modulePullbackDirectImageAdjunction _ _
        (zariskiLiftedRingedToposMorphism.{u,u+1} f))).symm
        (TwoSquare.mk _ _ _ _ (nativeZariskiModuleLift_pushforward f).choose.hom) =
      TwoSquare.mk _ _ _ _ (HodgeAtoms.Stack.nativeZariskiLift_pullback f) := by
    rw [← HodgeAtoms.Stack.nativeZariskiLift_pullback_mateEquiv, Equiv.symm_apply_apply]
  exact (congrArg (fun α => NatTrans.app α M) e).symm.trans (mateEquiv_symm_app_eq _ _ _ M)

/-- The transpose formula for the ordinary comparison, on complexes. -/
private theorem nativeZariskiLift_pullback_complex_eq {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex S.Modules ℤ) :
    letI : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).choose
    (NatTrans.mapHomologicalComplex
        (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain).app K =
      ((modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
          cochain).map (((nativeZariskiModuleLift S).mapHomologicalComplex cochain).map
            (((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
              cochain).unit.app K)) ≫
        ((modulePullback _ _
          (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain).map
          ((Functor.mapHomologicalComplexCompIso
              (nativeZariskiModuleLift_pushforward f).choose cochain ≪≫
            (Functor.mapHomologicalComplexCompIso
              (Iso.refl (nativeZariskiModuleLift X ⋙
                moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)))
                cochain).symm).hom.app
            (((Scheme.Modules.pullback f).mapHomologicalComplex cochain).obj K)) ≫
        ((modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
            cochain).counit.app
          (((nativeZariskiModuleLift X).mapHomologicalComplex cochain).obj
            (((Scheme.Modules.pullback f).mapHomologicalComplex cochain).obj K)) := by
  letI : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).choose
  exact mapHomologicalComplex_transpose (Scheme.Modules.pullbackPushforwardAdjunction f)
    (modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f))
    (nativeZariskiModuleLift_pushforward f).choose
    (HodgeAtoms.Stack.nativeZariskiLift_pullback f) (nativeZariskiLift_pullback_app_eq f) _ K

/-- The counit of the derived adjunction of lifted Zariski topoi is computed on complexes. -/
private theorem zariskiDerivedAdjunction_counit_app_Q {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex (SheafOfModules.{u+1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1)) ℤ) :
    letI : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).choose
    letI : ((moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain ⋙
        DerivedCategory.Q).HasRightDerivedFunctor (HomologicalComplex.quasiIso _ cochain) :=
      (hasRightDerived_of_kInjectiveReplacement (zariskiLiftedRingedToposMorphism.{u,u+1} f)
        (fun K => unbounded_k_injective_replacement _ _ _ K)).choose_spec
    (ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
        ((((moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
            (HomologicalComplex.quasiIso _ cochain)).app K) ≫
        (derivedPullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).derivedAdj.counit.app
          (DerivedCategory.Q.obj K) =
      (ringedToposPullbackCochainComparison _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).app
          (((moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain).obj K) ≫
        DerivedCategory.Q.map
          (((modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
            cochain).counit.app K) := by
  rw [derivedPullbackDirectImageAdjunction_derivedAdj]
  exact (ringedToposDerivedAdjunction_squares _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)
    (modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f))).2 K

/-- On a complex of native modules the inverse-image comparison is computed by the
comparison of the ordinary inverse images. -/
theorem nativeZariskiDerivedPullbackComparison_app_Q {X S : Scheme.{u}} (f : X ⟶ S)
    (K : CochainComplex S.Modules ℤ) :
    letI : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).choose
    (nativeZariskiDerivedPullbackComparison f).app (DerivedCategory.Q.obj K) ≫
        (nativeZariskiDerivedLift X).map (α[f].app K) =
      (ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
          ((nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom.app K) ≫
        (ringedToposPullbackCochainComparison _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).app
          (((nativeZariskiModuleLift S).mapHomologicalComplex cochain).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain).app K) ≫
        (nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.app
          (((Scheme.Modules.pullback f).mapHomologicalComplex cochain).obj K) := by
  letI : (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).choose
  letI : ((moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain ⋙
      DerivedCategory.Q).HasRightDerivedFunctor (HomologicalComplex.quasiIso _ cochain) :=
    (hasRightDerived_of_kInjectiveReplacement (zariskiLiftedRingedToposMorphism.{u,u+1} f)
      (fun K => unbounded_k_injective_replacement _ _ _ K)).choose_spec
  have hb : ∀ K : CochainComplex X.Modules ℤ,
      (nativeZariskiDerivedLift S).map
          ((Scheme.Modules.rightDerivedPushforwardUnit f).app K) ≫
        (nativeZariskiDerivedPushforwardComparison f).app (DerivedCategory.Q.obj K) = _ :=
    nativeZariskiDerivedPushforwardComparison_app_Q f
  have ht := nativeZariskiDerivedPullbackComparison_app f
  have hη := derivedAdjunction_unit_app_Q f
  have hε := zariskiDerivedAdjunction_counit_app_Q f
  have ht₀ := nativeZariskiLift_pullback_complex_eq f
  generalize nativeZariskiDerivedPullbackComparison f = θ at ht ⊢
  generalize nativeZariskiDerivedPushforwardComparison f = b at hb ht
  generalize (derivedPullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).derivedAdj = adj' at ht hε
  generalize Scheme.Modules.derivedAdjunction f = adj at ht hη
  generalize ringedToposPullbackCochainComparison _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f) = α' at hε ⊢
  generalize NatTrans.mapHomologicalComplex
      (HodgeAtoms.Stack.nativeZariskiLift_pullback f) cochain = t₀ at ht₀ ⊢
  generalize (nativeZariskiModuleLift S).mapDerivedCategoryFactors = φS at hb ⊢
  generalize (nativeZariskiModuleLift X).mapDerivedCategoryFactors = φX at hb ⊢
  generalize ((moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain ⋙
    DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso _ cochain) = β' at hb hε
  generalize Scheme.Modules.rightDerivedPushforwardUnit f = β at hb hη
  generalize α[f] = α at hη ⊢
  generalize ((modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
    cochain) = ordc at hε ht₀
  generalize ((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
    cochain) = ordf at hη ht₀
  refine Eq.trans ?_ ((derivedTranspose_counit
    (F₀ := (Scheme.Modules.pullback f).mapHomologicalComplex cochain)
    (G₀ := (Scheme.Modules.pushforward f).mapHomologicalComplex cochain)
    ordf
    (F₀' := (modulePullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain)
    (G₀' := (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex cochain)
    ordc
    (L₁ := DerivedCategory.Q) (L₂ := DerivedCategory.Q)
    (L₁' := DerivedCategory.Q) (L₂' := DerivedCategory.Q)
    (LF := L[f]) (RG := Stacks.Duality.derivedPushforward f) adj
    (LF' := ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u,u+1} f)) (RG' := unboundedTotalDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)) adj'
    (fun K => α.app K) (fun K => β.app K) α' (fun K => β'.app K) ?h1 ?h2
    (H₁ := (nativeZariskiModuleLift S).mapHomologicalComplex cochain)
    (H₂ := (nativeZariskiModuleLift X).mapHomologicalComplex cochain)
    (J₁ := nativeZariskiDerivedLift S) (J₂ := nativeZariskiDerivedLift X)
    φS.hom (fun K => φX.inv.app K) (fun K => (Functor.mapHomologicalComplexCompIso
        (nativeZariskiModuleLift_pushforward f).choose cochain ≪≫
          (Functor.mapHomologicalComplexCompIso
            (Iso.refl (nativeZariskiModuleLift X ⋙ moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)))
              cochain).symm).hom.app K)
    b ?h3 (fun K => θ.app K) ?h4 (fun K => t₀.app K) ?h5 K).trans ?_)
  case h1 => exact hη
  case h2 =>
    exact hε
  case h3 => exact hb
  case h4 => exact ht
  case h5 => exact ht₀
  all_goals rfl

end HodgeAtoms.SchemeEtaleZariski
