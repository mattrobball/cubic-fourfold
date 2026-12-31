module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeSingleIsFlatKFlat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_base_change_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDegreeZeroPullbackComparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open HodgeAtoms
open scoped HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms
  HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_additive
  HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_preservesFiniteLimits
  HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_preservesFiniteColimits

set_option quotPrecheck false in
local notation "αs[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose


theorem isIso_totalLeftDerivedCounit_single_of_flat {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : Y.Modules) (n : ℤ) (hM : _root_.Flat Y.sheaf M) :
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
        (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    IsIso (αs[f].app ((CochainComplex.singleFunctor Y.Modules n).obj M)) := by
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let AY := SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
  let AX := SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  let Pmap := (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  let L := (Pmap ⋙ DerivedCategory.Q (C := X.Modules)).totalLeftDerived
    DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
  let a := (Pmap ⋙ DerivedCategory.Q (C := X.Modules)).totalLeftDerivedCounit
    DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
  let K := (CochainComplex.singleFunctor Y.Modules n).obj M
  obtain ⟨hkflat, hterms⟩ := schemeSingleIsFlatKFlat Y M n hM
  have hc := schemeDerivedPullbackCounitIso f
    (fun K : CochainComplex Y.Modules ℤ => CochainComplex.IsKFlat K ∧
      ∀ m, _root_.Flat Y.sheaf (K.X m))
    (fun K => K.property)
    ⟨K, hkflat, hterms⟩
  dsimp only at hc
  let eC := DerivedCategory.quotientCompQhIso AY
  let eC' := DerivedCategory.quotientCompQhIso AX
  have heC : IsIso eC.hom := Iso.isIso_hom eC
  have heC' : IsIso eC'.inv := Iso.isIso_inv eC'
  haveI h_appL : IsIso (eC.hom.app K) := NatIso.isIso_app_of_isIso eC.hom K
  haveI h_appR : IsIso (eC'.inv.app (Pmap.obj K)) :=
    NatIso.isIso_app_of_isIso eC'.inv (Pmap.obj K)
  haveI hleft : IsIso (L.map (eC.hom.app K)) :=
    @Functor.map_isIso _ _ _ _ _ _ L (eC.hom.app K) h_appL
  have hα : IsIso (a.app K) := by
    have hc' : IsIso (L.map (eC.hom.app K) ≫ a.app K ≫ eC'.inv.app (Pmap.obj K)) := hc
    exact (@isIso_comp_right_iff _ _ _ _ _ (a.app K)
      (eC'.inv.app (Pmap.obj K)) h_appR).mp
      ((@isIso_comp_left_iff _ _ _ _ _ (L.map (eC.hom.app K))
        (a.app K ≫ eC'.inv.app (Pmap.obj K)) hleft).mp hc')
  exact hα

theorem schemeShiftedLinePullback_isIso {C T C' T' : Scheme.{0}} (p : C ⟶ T)
    (r : C' ⟶ T') (g : T' ⟶ T) (k : C' ⟶ C)
    (sq : IsPullback k r p g) (hp : PrestableFamily p) :
    IsIso (schemeShiftedLinePullback p r g k sq hp) := by
  classical
  rw [schemeShiftedLinePullback_def]
  letI : PrestableFamily r := PrestableFamily.of_isPullback sq
  let ω := schemeNodalDualizingLine (𝟙 T) p p (Category.comp_id p)
  let b := schemeNodalDualizingLineBaseChangeIso hp sq
  let F := Scheme.Modules.pullback k
  let Q := DerivedCategory.Q (C := C'.Modules)
  let K := (CochainComplex.singleFunctor C.Modules (-1)).obj ω
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback k) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := C'.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback k).choose
  have hω : Scheme.Modules.isFiniteLocallyFree C ω :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ⟨ω, schemeNodalDualizingLine_isInvertible (𝟙 T) p p (Category.comp_id p)⟩).property
  have hflat : _root_.Flat C.sheaf ω := schemeFiniteLocallyFree_flat C ω hω
  haveI hα : IsIso (αs[k].app K) :=
    isIso_totalLeftDerivedCounit_single_of_flat k ω (-1) hflat
  haveI h2 : IsIso (Q.map
      (((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) (-1)).app ω).hom ≫
        (CochainComplex.singleFunctor C'.Modules (-1)).map b.hom)) := by
    infer_instance
  exact IsIso.comp_isIso

theorem schemeDegreeZeroPullbackComparison_isIso_of_flat {C C' : Scheme.{0}}
    (g' : C' ⟶ C) (V : C.Modules) (hV : _root_.Flat C.sheaf V) :
    IsIso (schemeDegreeZeroPullbackComparison g' V) := by
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback g') (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := C'.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g').choose
  have hα := isIso_totalLeftDerivedCounit_single_of_flat g' V 0 hV
  haveI : IsIso (αs[g'].app ((CochainComplex.singleFunctor C.Modules 0).obj V)) := hα
  rw [schemeDegreeZeroPullbackComparison, derivedSingleCochainComparison]
  infer_instance

theorem nativeZariskiDerivedPullbackComparison_single_isIso_of_flat
    {X S : Scheme.{0}} (f : X ⟶ S) (N : S.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree S N) (n : ℤ) :
    IsIso ((SchemeEtaleZariski.nativeZariskiDerivedPullbackComparison f).app
      ((DerivedCategory.singleFunctor S.Modules n).obj N)) := by
  classical
  letI : (modulePullback _ _
      (SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{0,1} f)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _
      (SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{0,1} f)).choose
  let K := (CochainComplex.singleFunctor S.Modules n).obj N
  have hFlat : _root_.Flat.{1}
      (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{0,1} S).1
      ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj N) :=
    nativeZariskiModuleLift_flat_obj S
      (schemeFiniteLocallyFree_flat S N hN)
  have := hFlat.1
  have := hFlat.2
  have hs : IsIso ((ringedToposPullbackCochainComparison _ _
      (SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{0,1} f)).app
        ((CochainComplex.singleFunctor _ n).obj
          ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj N))) := by
    refine Sheaf.cochainComparison_isIso_of_flat_kflat _ _
      (SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{0,1} f)
      ((CochainComplex.singleFunctor _ n).obj
        ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj N)) (fun m => ?_)
      (CochainComplex.isKFlat_single_of_flat
        ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj N) n)
    by_cases hm : m = n
    · subst m
      let R := (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{0,1} S).1
      let _ : MonoidalPreadditive (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) :=
        TauCeti.SheafOfModules.monoidalPreadditive R
      exact (exactFunctor (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))).prop_of_iso
        ((tensoringLeft (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))).mapIso
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n
            ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj N)).symm) hFlat
    · exact Sheaf.isZero_flat.{1}
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{0,1} S).1 _
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n
          ((SchemeEtaleZariski.nativeZariskiModuleLift S).obj N) m hm)
  have hcc : IsIso ((ringedToposPullbackCochainComparison _ _
      (SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{0,1} f)).app
        (((SchemeEtaleZariski.nativeZariskiModuleLift S).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) :=
    (NatTrans.isIso_app_iff_of_iso _
      ((HomologicalComplex.singleMapHomologicalComplex
        (SchemeEtaleZariski.nativeZariskiModuleLift S) (ComplexShape.up ℤ) n).app N)).mpr hs
  have := HodgeAtoms.Stack.nativeZariskiLift_pullback_isIso f
  haveI hccI : IsIso ((ringedToposPullbackCochainComparison _ _
      (SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{0,1} f)).app
        (((SchemeEtaleZariski.nativeZariskiModuleLift S).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) := hcc
  haveI hpb : IsIso ((NatTrans.mapHomologicalComplex
      (HodgeAtoms.Stack.nativeZariskiLift_pullback f) (ComplexShape.up ℤ)).app K) := by
    have hcomp : ∀ i, IsIso (((NatTrans.mapHomologicalComplex
        (HodgeAtoms.Stack.nativeZariskiLift_pullback f) (ComplexShape.up ℤ)).app K).f i) :=
      fun i =>
      inferInstanceAs (IsIso ((HodgeAtoms.Stack.nativeZariskiLift_pullback f).app (K.X i)))
    exact HomologicalComplex.Hom.isIso_of_components _
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  haveI hαK : IsIso (αs[f].app K) :=
    isIso_totalLeftDerivedCounit_single_of_flat f N n
      (schemeFiniteLocallyFree_flat S N hN)
  haveI hf1 : IsIso ((ringedToposTotalLeftPullback _ _
      (SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{0,1} f)).map
        ((SchemeEtaleZariski.nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom.app K)) := by
    haveI hmd : IsIso (SchemeEtaleZariski.nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom :=
      Iso.isIso_hom _
    haveI hmdapp : IsIso
        ((SchemeEtaleZariski.nativeZariskiModuleLift S).mapDerivedCategoryFactors.hom.app K) :=
      NatIso.isIso_app_of_isIso _ K
    exact Functor.map_isIso _ _
  haveI hf4 : IsIso ((SchemeEtaleZariski.nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.app
      (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
    haveI hmd : IsIso (SchemeEtaleZariski.nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv :=
      Iso.isIso_inv _
    haveI hmdapp : IsIso
        ((SchemeEtaleZariski.nativeZariskiModuleLift X).mapDerivedCategoryFactors.inv.app
          (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
      NatIso.isIso_app_of_isIso _ _
    exact hmdapp
  haveI hpbQ : IsIso ((DerivedCategory.Q).map
      ((NatTrans.mapHomologicalComplex
        (HodgeAtoms.Stack.nativeZariskiLift_pullback f) (ComplexShape.up ℤ)).app K)) := by
    exact Functor.map_isIso _ _
  haveI hK : IsIso ((SchemeEtaleZariski.nativeZariskiDerivedPullbackComparison f).app
      (DerivedCategory.Q.obj K) ≫
      (SchemeEtaleZariski.nativeZariskiDerivedLift X).map (αs[f].app K)) := by
    rw [SchemeEtaleZariski.nativeZariskiDerivedPullbackComparison_app_Q f K]
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
    · exact hf1
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · exact hccI
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact hpbQ
        · exact hf4
  haveI hmapα : IsIso ((SchemeEtaleZariski.nativeZariskiDerivedLift X).map
      (αs[f].app K)) := Functor.map_isIso _ (αs[f].app K)
  have hθQ : IsIso ((SchemeEtaleZariski.nativeZariskiDerivedPullbackComparison f).app
      (DerivedCategory.Q.obj K)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hmapα hK
  have he : (DerivedCategory.singleFunctor S.Modules n).obj N ≅
      (DerivedCategory.Q).obj K :=
    (DerivedCategory.singleFunctorIsoCompQ S.Modules n).app N
  exact (NatTrans.isIso_app_iff_of_iso
    (SchemeEtaleZariski.nativeZariskiDerivedPullbackComparison f) he).mpr hθQ

theorem nativeEtaleDerivedPullbackComparison_single_isIso_of_flat
    {X S : Scheme.{0}} (f : X ⟶ S) (N : S.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree S N) (n : ℤ) :
    IsIso ((SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison f).app
      ((DerivedCategory.singleFunctor S.Modules n).obj N)) := by
  classical
  haveI hθ : IsIso ((SchemeEtaleZariski.nativeZariskiDerivedPullbackComparison f).app
      ((DerivedCategory.singleFunctor S.Modules n).obj N)) :=
    nativeZariskiDerivedPullbackComparison_single_isIso_of_flat f N hN n
  let eχ := SchemeEtaleZariski.schemeEtaleZariskiDerivedPullbackComparison f
  have heχ : IsIso eχ.inv := Iso.isIso_inv eχ
  haveI hχapp : IsIso (eχ.inv.app
      ((SchemeEtaleZariski.nativeZariskiDerivedLift S).obj
        ((DerivedCategory.singleFunctor S.Modules n).obj N))) :=
    NatIso.isIso_app_of_isIso eχ.inv _
  haveI hmap : IsIso ((ringedToposTotalLeftPullback _ _
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).map
      ((SchemeEtaleZariski.nativeZariskiDerivedPullbackComparison f).app
        ((DerivedCategory.singleFunctor S.Modules n).obj N))) :=
    Functor.map_isIso _ _
  rw [SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison_app]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hχapp hmap

end HodgeAtoms

