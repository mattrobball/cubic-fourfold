module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.flasque_pushforward_acyclic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.api
public import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
public import StacksFrontier.AlgebraicGeometry.DerivedAcyclic.BoundedBelowComparison
public import StacksFrontier.Homology.Injectives.Spaltenstein.RightDerivedFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Flasque

namespace HodgeAtoms.SchemeEtaleZariski

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u

/-- The native-to-lifted Zariski comparison of derived direct images is an isomorphism at every
complex whose cohomology is bounded below. -/
theorem nativeZariskiDerivedPushforwardComparison_isIso_of_isGE {X S : Scheme.{u}} (f : X ⟶ S)
    (A : DerivedCategory X.Modules) (b : ℤ) [A.IsGE b] :
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
      zariskiHasDerivedCategory X
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :=
      zariskiHasDerivedCategory S
    IsIso ((nativeZariskiDerivedPushforwardComparison f).app
      A) := by
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (liftedRing X)) := zariskiHasDerivedCategory X
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (liftedRing S)) := zariskiHasDerivedCategory S
  let φ := zariskiLiftedRingedToposMorphism.{u,u+1} f
  let G := Sheaf.moduleDirectImage φ
  let FX := nativeZariskiModuleLift X
  let FS := nativeZariskiModuleLift S
  let JX := nativeZariskiDerivedLift X
  let JS := nativeZariskiDerivedLift S
  let qX := DerivedCategory.Q (C := X.Modules)
  let qS := DerivedCategory.Q (C := S.Modules)
  let qX' := DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing X))
  let qS' := DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing S))
  let W' := HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ)
  have hder := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.hasRightDerived_of_kInjectiveReplacement φ
    (fun K => _root_.unbounded_k_injective_replacement _ _ (liftedRing X) K)
  letI : G.Additive := hder.choose
  letI : Limits.PreservesFiniteLimits G :=
    moduleDirectImage_lifted_preservesFiniteLimits f
  haveI : (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ qS').HasRightDerivedFunctor W' :=
    hder.choose_spec
  let R := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ
  let K0 : CochainComplex X.Modules ℤ := qX.objPreimage A
  let e0 : qX.obj K0 ≅ A := qX.objObjPreimageIso A
  have hK0GE : K0.IsGE b := (DerivedCategory.isGE_Q_obj_iff K0 b).1
    ((DerivedCategory.TStructure.t (C := X.Modules)).isGE_of_iso e0.symm b)
  obtain ⟨Rres, _, hRGE⟩ :=
    Stacks.CochainComplex.exists_injectiveResolution_isStrictlyGE b K0
  let I : CochainComplex X.Modules ℤ := Rres.cocomplex
  let ι : K0 ⟶ I := Rres.ι
  have hι : QuasiIso ι := Rres.quasiIso
  have hIge : I.IsStrictlyGE b := hRGE
  haveI : I.IsStrictlyGE b := hIge
  have hIinj : ∀ n : ℤ, Injective (I.X n) := Rres.injective
  haveI : ∀ n : ℤ, Injective (I.X n) := hIinj
  haveI : I.IsKInjective := CochainComplex.isKInjective_of_injective I b
  have hιQ : IsIso (qX.map ι) := (DerivedCategory.isIso_Q_map_iff_quasiIso (C := X.Modules) ι).2 hι
  let eK : A ≅ qX.obj I := e0.symm.trans (asIso (qX.map ι))
  refine (NatTrans.isIso_app_iff_of_iso (nativeZariskiDerivedPushforwardComparison f) eK).2 ?_
  -- comparison at qX.obj I
  let βf : (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ qS ⟶
      qX ⋙ Stacks.Duality.derivedPushforward f :=
    Scheme.Modules.rightDerivedPushforwardUnit f
  haveI : FX.Faithful := (nativeZariskiModuleLift_full_and_faithful X).2
  letI : FX.Additive := (nativeZariskiModuleLift_exact X).1
  letI : Limits.PreservesFiniteLimits FX := (nativeZariskiModuleLift_exact X).2.1
  letI : Limits.PreservesFiniteColimits FX := (nativeZariskiModuleLift_exact X).2.2
  letI : FS.Additive := (nativeZariskiModuleLift_exact S).1
  letI : Limits.PreservesFiniteLimits FS := (nativeZariskiModuleLift_exact S).2.1
  letI : Limits.PreservesFiniteColimits FS := (nativeZariskiModuleLift_exact S).2.2
  letI : FX.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive FX
  letI : FS.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive FS
  letI : G.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive G
  let K : CochainComplex (SheafOfModules.{u + 1} (liftedRing X)) ℤ :=
    (FX.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have hK_ge : K.IsStrictlyGE b :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff (F := FX) (K := I) b).2 hIge
  haveI : K.IsStrictlyGE b := hK_ge
  have hK_plus : CochainComplex.plus (SheafOfModules.{u + 1} (liftedRing X)) K :=
    (CochainComplex.plus_iff (SheafOfModules.{u + 1} (liftedRing X)) K).2 ⟨b, hK_ge⟩
  -- acyclicity of terms
  have hterm_raw : ∀ n : ℤ,
      Stacks.CategoryTheory.Functor.rightAcyclic
        (Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f))
        ((((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X n) := by
    intro n
    haveI : Injective (I.X n) := hIinj n
    have hfl : IsFlasqueSheaf ((SheafOfModules.toSheaf (liftedRing X)).obj
        ((nativeZariskiModuleLift X).obj (I.X n))) :=
      flasqueSheaf_nativeZariskiModuleLift_of_injective X (I.X n)
    exact flasqueSheaf_moduleDirectImage_rightAcyclic f
      ((nativeZariskiModuleLift X).obj (I.X n)) hfl
  have hKraw_ge : CochainComplex.IsStrictlyGE
      (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) b :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff
      (F := nativeZariskiModuleLift X) (K := I) b).2 hIge
  have hKraw_plus : CochainComplex.plus
      (SheafOfModules.{u + 1} (liftedRing X))
      ((((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    (CochainComplex.plus_iff (SheafOfModules.{u + 1} (liftedRing X))
      ((((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))).2
      ⟨b, hKraw_ge⟩
  haveI : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
      (zariskiLiftedRingedToposMorphism.{u,u+1} f)).IsRightDerivedFunctor
      (HodgeAtoms.Stack.unboundedTotalDirectImageComparison
        (zariskiLiftedRingedToposMorphism.{u,u+1} f))
      (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ)) :=
    HodgeAtoms.Stack.unboundedTotalDirectImage_isRightDerivedFunctor
      (zariskiLiftedRingedToposMorphism.{u,u+1} f)
  have hcompU_iso_raw : IsIso
      ((HodgeAtoms.Stack.unboundedTotalDirectImageComparison
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).app
        ((HomotopyCategory.quotient (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ)).obj
          (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) :=
    Stacks.DerivedAcyclic.isIso_app_of_plus_of_rightAcyclic
      (F := Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f))
      (RF := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
        (zariskiLiftedRingedToposMorphism.{u,u+1} f))
      (α := HodgeAtoms.Stack.unboundedTotalDirectImageComparison
        (zariskiLiftedRingedToposMorphism.{u,u+1} f))
      ((((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
      hKraw_plus hterm_raw
  have hcmpU_app_raw :
      (HodgeAtoms.Stack.unboundedTotalDirectImageComparison
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).app
        ((HomotopyCategory.quotient (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ)).obj
          (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) =
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u + 1} (liftedRing S))).hom.app
          (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
            (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
        ((((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing S))).totalRightDerivedUnit
          (DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing X)))
          (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ))).app
          (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
          (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
          ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u + 1} (liftedRing X))).inv.app
            (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
    simpa only [HomotopyCategory.quotient_obj_as] using
      (HodgeAtoms.Stack.unboundedTotalDirectImageComparison_app
        (φ := zariskiLiftedRingedToposMorphism.{u,u+1} f)
        (Y := (HomotopyCategory.quotient (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ)).obj
          (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))
  have hε_iso_raw : IsIso ((((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
    (ComplexShape.up ℤ) ⋙
  DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing S))).totalRightDerivedUnit
  (DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing X)))
  (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ))).app
  (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
    let F3 := ((((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
    (ComplexShape.up ℤ) ⋙
  DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing S))).totalRightDerivedUnit
  (DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing X)))
  (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ))).app
  (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    let A1 := (DerivedCategory.quotientCompQhIso (SheafOfModules.{u + 1} (liftedRing S))).hom.app
      (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    let A2 := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
        (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u + 1} (liftedRing X))).inv.app
        (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    haveI : IsIso A1 := inferInstance
    haveI : IsIso A2 := inferInstance
    have hmid : IsIso (A1 ≫ F3 ≫ A2) := by
      have hEq : A1 ≫ F3 ≫ A2 =
          (HodgeAtoms.Stack.unboundedTotalDirectImageComparison
            (zariskiLiftedRingedToposMorphism.{u,u+1} f)).app
            ((HomotopyCategory.quotient (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ)).obj
              (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
        simpa only [F3, A1, A2] using hcmpU_app_raw.symm
      rw [hEq]
      exact hcompU_iso_raw
    have hbc : IsIso (F3 ≫ A2) := IsIso.of_isIso_comp_left A1 (F3 ≫ A2)
    haveI : IsIso (F3 ≫ A2) := hbc
    have hF3 : IsIso F3 := IsIso.of_isIso_comp_right F3 A2
    simpa only [F3] using hF3
  -- comparison equation from the API
  have hcmp_eq := nativeZariskiDerivedPushforwardComparison_app_Q f I
  -- Show the two sides make sense and conclude
  have hβf_iso : IsIso ((Scheme.Modules.rightDerivedPushforwardUnit f).app I) := by
    have hF_inv : Stacks.Injectives.KInjectiveResolution.InvertsQuasiIsoOfIsKInjective
        ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := S.Modules)) :=
      Stacks.Injectives.KInjectiveResolution.invertsQuasiIso_mapHomologicalComplex_comp_Q
        (Scheme.Modules.pushforward f)
    haveI : (Stacks.Duality.derivedPushforward f).IsRightDerivedFunctor
        (Scheme.Modules.rightDerivedPushforwardUnit f)
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
      Scheme.Modules.rightDerivedPushforward_isRightDerivedFunctor f
    exact Stacks.Injectives.KInjectiveResolution.isIso_app_of_isKInjective
      (F := (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := S.Modules))
      (L := DerivedCategory.Q (C := X.Modules))
      (RF := Stacks.Duality.derivedPushforward f)
      (α := Scheme.Modules.rightDerivedPushforwardUnit f)
      hF_inv I (by infer_instance)
  have hleft_iso : IsIso (JS.map ((Scheme.Modules.rightDerivedPushforwardUnit f).app I)) :=
    inferInstance
  have hRHS_iso : IsIso ((nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom.app
            (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          (DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing S))).map
            ((Functor.mapHomologicalComplexCompIso (nativeZariskiModuleLift_pushforward f).choose
                (ComplexShape.up ℤ) ≪≫
              (Functor.mapHomologicalComplexCompIso
                (Iso.refl (nativeZariskiModuleLift X ⋙
                  Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)))
                (ComplexShape.up ℤ)).symm).hom.app I) ≫
          (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).mapHomologicalComplex
                (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing S))).totalRightDerivedUnit
            (DerivedCategory.Q (C := SheafOfModules.{u + 1} (liftedRing X)))
            (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (liftedRing X)) (ComplexShape.up ℤ))).app
            (((nativeZariskiModuleLift X).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
            (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map
            ((nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.app I)) := by
    refine IsIso.comp_isIso' ?_ ?_
    · infer_instance
    refine IsIso.comp_isIso' ?_ ?_
    · infer_instance
    refine IsIso.comp_isIso' ?_ ?_
    · exact hε_iso_raw
    · infer_instance
  haveI : IsIso (JS.map ((Scheme.Modules.rightDerivedPushforwardUnit f).app I) ≫
      (nativeZariskiDerivedPushforwardComparison f).app (qX.obj I)) := by
    rw [hcmp_eq]
    exact hRHS_iso
  exact IsIso.of_isIso_comp_left (JS.map ((Scheme.Modules.rightDerivedPushforwardUnit f).app I))
    ((nativeZariskiDerivedPushforwardComparison f).app (qX.obj I))

@[blueprint "native_zariski_derived_pushforward_comparison_isIso_single"]
theorem nativeZariskiDerivedPushforwardComparison_isIso_single {X S : Scheme.{u}} (f : X ⟶ S)
    (E : X.Modules) :
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
      zariskiHasDerivedCategory X
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :=
      zariskiHasDerivedCategory S
    IsIso ((nativeZariskiDerivedPushforwardComparison f).app
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)) :=
  nativeZariskiDerivedPushforwardComparison_isIso_of_isGE f
    ((DerivedCategory.singleFunctor X.Modules 0).obj E) 0

end HodgeAtoms.SchemeEtaleZariski
