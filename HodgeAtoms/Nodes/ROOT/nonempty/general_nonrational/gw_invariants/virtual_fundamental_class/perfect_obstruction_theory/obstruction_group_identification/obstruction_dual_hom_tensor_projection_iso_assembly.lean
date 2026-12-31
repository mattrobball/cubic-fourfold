module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_isIso_of_slices_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_projection_iso_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.projection_morphism_monoidal_mate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_fibre_product_pullback_comparison_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_total_left_pullback_on_cochains
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.scheme_derived_tensor_comparison

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] HodgeAtoms.Stack.preservesSheafificationForgetAddCommGrpCatInst
attribute [local instance] HodgeAtoms.Stack.wEqualsLocallyBijectiveAddCommGrpCatInst
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Pulling back the canonical projection morphism `γ(Av[0], J[-i])` along an étale map from
an affine nodal chart base yields an isomorphism. -/
theorem nodalChartPullback_isIso_gamma
    {U M T' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (g' : StackInGroupoids.Hom T' M)
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hT : IsDeligneMumford T')
    (hCharts : hasAffineNodalSchemeCharts π)
    (Av : DifferentialStackModules (twoFibreProductStack π g'))
    (hAvfin : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (Ret[twoFibreProductStack π g'])) Av)
    (J : DifferentialStackModules T')
    (hJ : SheafOfModules.isQuasicoherent (ringCatSheaf (Ret[T'])) J)
    (i : ℤ)
    (Un : NodalSchemeChart π) (hAff : IsAffine Un.base)
    (t : (ofAlgSpace (AlgSpace.ofScheme.obj Un.base)).toSchPseudofunctor.StrongTrans
      T'.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (cell : Cell(schemeStack Un.base, M; t.vcomp g', Un.toBase)) :
    let P := twoFibreProductStack π g'
    let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
    let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
    let hTj := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Un.base)
    let φ := inducedEtaleRingedToposMorphism t hT hTj
    let Lj := Sheaf.ringedToposTotalLeftPullback (Ret[T']) (Ret[schemeStack Un.base]) φ
    let γ := (canonicalProjectionMorphism (Ret[T']) (Ret[P])
      (inducedEtaleRingedToposMorphism πT hT hP)).1
    let A0 := (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj Av
    let Ji := (DerivedCategory.singleFunctor (DifferentialStackModules T') (-i)).obj J
    IsIso (Lj.map (γ A0 Ji)) := by
  intro P hP πT hTj φ Lj γ A0 Ji
  let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
  let L := Sheaf.ringedToposTotalLeftPullback (Ret[T']) (Ret[P])
    (inducedEtaleRingedToposMorphism πT hT hP)
  have hfπ : IsRepresentableWith (fun _ _ _ => True) πT := by
    have hfFlat := (nodalSchemeCharts_proper_flat_fp π hU hM hCharts).2
    have hfπ' : IsRepresentableWith (fun _ _ _ => True) π :=
      ⟨hfFlat.1, hfFlat.2.1, fun Z v => ⟨(hfFlat.2.2 Z v).choose, trivial⟩⟩
    exact twoFibreProductSnd_isRepresentableWith π g' hfπ'
  let Q := twoFibreProductStack πT t
  let q : StackInGroupoids.Hom Q (schemeStack Un.base) := TauCeti.Stack.twoFiberProduct.snd πT t
  let p : StackInGroupoids.Hom Q P := TauCeti.Stack.twoFiberProduct.fst πT t
  let hQ := dmStackFibreProduct_isDeligneMumford πT t hP hT hTj
  let ρ := inducedEtaleRingedToposMorphism q hTj hQ
  let Rρ := unboundedTotalDirectImage ρ
  let p' := inducedEtaleRingedToposMorphism p hP hQ
  let Lπ' := Sheaf.ringedToposTotalLeftPullback (Ret[P]) (Ret[Q]) p'
  let θ := dmEtaleDerivedFibreProductPullbackComparison πT t hP hT hTj hQ
  let b := dmDerivedBaseChangeComparison πT t hP hT hTj hQ
  let γ' := (canonicalProjectionMorphism (Ret[schemeStack Un.base]) (Ret[Q]) ρ).1
  let Lρ' := Sheaf.ringedToposTotalLeftPullback (Ret[schemeStack Un.base]) (Ret[Q]) ρ
  let : L.Braided := Sheaf.pullback_symmetric_monoidal (Ret[T']) (Ret[P])
    (inducedEtaleRingedToposMorphism πT hT hP)
  let : Lπ'.Braided := Sheaf.pullback_symmetric_monoidal (Ret[P]) (Ret[Q]) p'
  let : Lj.Braided := Sheaf.pullback_symmetric_monoidal (Ret[T'])
    (Ret[schemeStack Un.base]) φ
  let : Lρ'.Braided := Sheaf.pullback_symmetric_monoidal
    (Ret[schemeStack Un.base]) (Ret[Q]) ρ
  let adjφ := (Sheaf.derivedPullbackDirectImageAdjunction (Ret[T']) (Ret[P])
    (inducedEtaleRingedToposMorphism πT hT hP)).derivedAdj
  let adjρ := (Sheaf.derivedPullbackDirectImageAdjunction
    (Ret[schemeStack Un.base]) (Ret[Q]) ρ).derivedAdj
  let θ' : Lj ⋙ Lρ' ≅ L ⋙ Lπ' := θ
  have : NatTrans.IsMonoidal θ'.hom :=
    dmEtaleDerivedFibreProductPullbackComparison_isMonoidal πT t hP hT hTj hQ
  have hb : b = mateEquiv adjφ adjρ θ'.hom := rfl
  have hγ : γ = fun E K₀ => adjφ.homEquiv (RT.obj E ⊗ K₀) (E ⊗ L.obj K₀)
      ((Functor.Monoidal.μIso L (RT.obj E) K₀).inv ≫
        tensorHom (adjφ.counit.app E) (𝟙 (L.obj K₀))) :=
    (Sheaf.canonicalProjectionMorphism (Ret[T']) (Ret[P])
      (inducedEtaleRingedToposMorphism πT hT hP)).2.1
  have hγ' : γ' = fun E K₀ => adjρ.homEquiv (Rρ.obj E ⊗ K₀) (E ⊗ Lρ'.obj K₀)
      ((Functor.Monoidal.μIso Lρ' (Rρ.obj E) K₀).inv ≫
        tensorHom (adjρ.counit.app E) (𝟙 (Lρ'.obj K₀))) :=
    (Sheaf.canonicalProjectionMorphism (Ret[schemeStack Un.base]) (Ret[Q]) ρ).2.1
  have hkey2 := projectionMorphismMonoidalMateSquare L RT Lj Lπ' Lρ' Rρ adjφ adjρ θ' A0 Ji
  have hm : IsIso ((Functor.Monoidal.μIso Lπ' A0 (L.obj Ji)).inv ≫
      tensorHom (𝟙 (Lπ'.obj A0)) (θ.inv.app Ji)) := by
    have : IsIso (tensorHom (𝟙 (Lπ'.obj A0)) (θ.inv.app Ji)) := by
      rw [MonoidalCategory.tensorHom_def]; infer_instance
    infer_instance
  have hb1 : IsIso (b.app A0) := dmEtaleBaseChange πT t hP hT hTj hQ hfπ ht A0
  have hb2 : IsIso (b.app (A0 ⊗ L.obj Ji)) :=
    dmEtaleBaseChange πT t hP hT hTj hQ hfπ ht (A0 ⊗ L.obj Ji)
  have hu : IsIso (b.app (A0 ⊗ L.obj Ji) ≫ Rρ.map
      ((Functor.Monoidal.μIso Lπ' A0 (L.obj Ji)).inv ≫
        tensorHom (𝟙 (Lπ'.obj A0)) (θ.inv.app Ji))) := by
    have : IsIso (Rρ.map ((Functor.Monoidal.μIso Lπ' A0 (L.obj Ji)).inv ≫
        tensorHom (𝟙 (Lπ'.obj A0)) (θ.inv.app Ji))) := Functor.map_isIso Rρ _
    infer_instance
  have hv' : IsIso ((Functor.Monoidal.μIso Lj (RT.obj A0) Ji).inv ≫
      tensorHom ((mateEquiv adjφ adjρ θ'.hom).app A0) (𝟙 (Lj.obj Ji))) := by
    rw [← hb]
    have : IsIso (tensorHom (b.app A0) (𝟙 (Lj.obj Ji))) := by
      rw [MonoidalCategory.tensorHom_def]; infer_instance
    infer_instance
  have hs2 : Lj.map (γ A0 Ji) ≫ b.app (A0 ⊗ L.obj Ji) ≫ Rρ.map
        ((Functor.Monoidal.μIso Lπ' A0 (L.obj Ji)).inv ≫
          tensorHom (𝟙 (Lπ'.obj A0)) (θ.inv.app Ji)) =
      (Functor.Monoidal.μIso Lj (RT.obj A0) Ji).inv ≫
        tensorHom ((mateEquiv adjφ adjρ θ'.hom).app A0) (𝟙 (Lj.obj Ji)) ≫
          γ' (Lπ'.obj A0) (Lj.obj Ji) := by
    rw [hγ, hγ', hb]
    exact hkey2
  have hIsoγ : IsIso (γ' (Lπ'.obj A0) (Lj.obj Ji)) :=
    nodalChartBaseChange_isIso_gamma π g' hM hU hT hCharts Av hAvfin J hJ i Un hAff t cell
  apply (isIso_comp_right_iff (Lj.map (γ A0 Ji))
    (b.app (A0 ⊗ L.obj Ji) ≫ Rρ.map
      ((Functor.Monoidal.μIso Lπ' A0 (L.obj Ji)).inv ≫
        tensorHom (𝟙 (Lπ'.obj A0)) (θ.inv.app Ji)))).mp _
  rw [hs2, ← Category.assoc]
  exact (isIso_comp_left_iff _ (γ' (Lπ'.obj A0) (Lj.obj Ji))).mpr hIsoγ

/-- If the derived pullback along an étale scheme chart `t : schemeStack Tj ⟶ T'` sends a
morphism `u` in `Der[T']` to an isomorphism, then the slice-restriction derived functor over
that chart sends `u` to an isomorphism. -/
theorem etaleChartSlice_isIso_of_pullback_isIso
    {T' : StackInGroupoids.{0}} (hT : IsDeligneMumford T')
    (Tj : Scheme.{0})
    (t : (ofAlgSpace (AlgSpace.ofScheme.obj Tj)).toSchPseudofunctor.StrongTrans
      T'.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    [hDC : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf ((Ret[T']).over ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩)))]
    {X Y : Der[T']} (u : X ⟶ Y)
    (hu : IsIso ((Sheaf.ringedToposTotalLeftPullback (Ret[T']) (Ret[schemeStack Tj])
      (inducedEtaleRingedToposMorphism t hT
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Tj)))).map u)) :
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T']))
      ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T']))
      ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩).1.2
    letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T']))
      ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T']))
          ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩).1.2
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩)) :=
      hDC
    IsIso ((SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T']))
      ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩).mapDerivedCategory.map u) := by
  let W0 : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj Tj, t, ht⟩
  letI : Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) W0) :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) W0).1.1
  letI : Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) W0) :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) W0).1.2
  letI : (SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) W0).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf (Ret[T'])) W0).1.2
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over W0)) := hDC
  let hTj := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Tj)
  let φ := inducedEtaleRingedToposMorphism t hT hTj
  let Lj := Sheaf.ringedToposTotalLeftPullback (Ret[T']) (Ret[schemeStack Tj]) φ
  haveI : (normalChartSliceModules hT W0).IsEquivalence :=
    normalChartSliceModules_isEquivalence T' hT W0
  obtain ⟨e⟩ := etaleSchemeChartPullbackSliceIsoGeneral hT t ht
  letI : (Sheaf.modulePullback (Ret[T']) (Ret[schemeStack Tj]) φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ret[T']) (Ret[schemeStack Tj]) φ).choose
  let Fslice := SheafOfModules.overFunctor.{1} (ringCatSheaf (Ret[T'])) W0
  let Eslice := (normalChartSliceModules hT W0).asEquivalence
  haveI : Eslice.functor.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have ecomp : DerivedCategory.Q ⋙
        (Fslice.mapDerivedCategory ⋙ Eslice.functor.mapDerivedCategory) ≅
      (Sheaf.modulePullback (Ret[T']) (Ret[schemeStack Tj]) φ).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Fslice.mapDerivedCategoryFactors Eslice.functor.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ Eslice.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e.symm (ComplexShape.up ℤ))
        DerivedCategory.Q
  haveI : (Fslice.mapDerivedCategory ⋙ Eslice.functor.mapDerivedCategory).IsLeftDerivedFunctor
      ecomp.hom (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ ecomp
  haveI := Sheaf.ringedToposTotalLeftPullback_onCochains (Ret[T']) (Ret[schemeStack Tj]) φ
  let φDer : Lj ≅ Fslice.mapDerivedCategory ⋙ Eslice.functor.mapDerivedCategory :=
    Functor.leftDerivedUnique (Fslice.mapDerivedCategory ⋙ Eslice.functor.mapDerivedCategory) Lj
      (Sheaf.ringedToposPullbackCochainComparison (Ret[T']) (Ret[schemeStack Tj]) φ)
      ecomp.hom (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  haveI : IsIso (Eslice.functor.mapDerivedCategory.map (Fslice.mapDerivedCategory.map u)) :=
    (NatIso.isIso_map_iff φDer u).mp hu
  have hGG : Eslice.functor.mapDerivedCategory ⋙ Eslice.inverse.mapDerivedCategory ≅
      𝟭 (DerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over W0))) :=
    Functor.mapDerivedCategoryCompIso Eslice.functor Eslice.inverse ≪≫
      CategoryTheory.Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over W0))
          (ComplexShape.up ℤ))
        ((Eslice.functor ⋙ Eslice.inverse).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        ((𝟭 (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over W0))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        (Eslice.functor ⋙ Eslice.inverse).mapDerivedCategory
        (𝟭 (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over W0))).mapDerivedCategory
        (Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso (Iso.refl (Eslice.functor ⋙ Eslice.inverse))
            (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
          Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso Eslice.unitIso.symm
            (ComplexShape.up ℤ)) DerivedCategory.Q) ≪≫
      Functor.mapDerivedCategoryIdIso (SheafOfModules.{1} ((ringCatSheaf (Ret[T'])).over W0))
  exact (NatIso.isIso_map_iff hGG _).mp (Eslice.inverse.mapDerivedCategory.map_isIso _)

end HodgeAtoms.Stack
