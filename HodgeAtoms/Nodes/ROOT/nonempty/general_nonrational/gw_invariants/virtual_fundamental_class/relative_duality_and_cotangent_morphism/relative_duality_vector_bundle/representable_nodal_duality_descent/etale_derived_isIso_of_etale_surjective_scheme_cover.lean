module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.AB
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_inverse_image_restriction
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_ringed_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_isIso_of_slices_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_total_left_pullback_on_cochains
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open CategoryTheory.Sheaf

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The module pullback along a representable étale scheme chart is, as a functor, the
restriction of modules to the étale slice over the chart followed by the canonical
slice-module transport to the small étale site of the chart scheme. -/
private theorem etaleSchemeChartPullback_sliceIso
    {S : StackInGroupoids.{0}} (hS : IsDeligneMumford S)
    {T : Scheme.{0}} (g : StackInGroupoids.Hom (schemeStack T) S)
    (het : IsRepresentableWith (HoldsViaSome @Etale) g) :
    Nonempty
      (Sheaf.modulePullback (structureSheafCommRing S.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hS (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))) ≅
        SheafOfModules.overFunctor
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
            { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het } ⋙
          normalChartSliceModules hS
            { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het }) :=
  etaleSchemeChartPullbackSliceIsoGeneral hS g het

universe uA uB uC vA vB vC wA wB wC

/-- If a left derived functor `L` for `P` sends `u` to an isomorphism, where
`P ≅ F ⋙ G` for an exact `F` and an equivalence `G`, then the derived functor
of `F` sends `u` to an isomorphism. -/
private theorem isIso_mapDerivedCategory_of_equiv_comp
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
    {F : A ⥤ B} [F.Additive] [Limits.PreservesFiniteLimits F]
      [Limits.PreservesFiniteColimits F]
    (E : B ≌ C) [E.functor.Additive] [Limits.PreservesFiniteLimits E.functor]
      [Limits.PreservesFiniteColimits E.functor]
    {P : A ⥤ C} [P.Additive] (e : P ≅ F ⋙ E.functor)
    {L : DerivedCategory A ⥤ DerivedCategory C}
    {α : DerivedCategory.Q ⋙ L ⟶
      P.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (hL : L.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))
    {X Y : DerivedCategory A} (u : X ⟶ Y)
    (hu : IsIso (L.map u)) :
    IsIso (F.mapDerivedCategory.map u) := by
  -- The composite of the derived functors of `F` and `E.functor`, precomposed with
  -- localization, is identified with degreewise `P` followed by localization.
  have ecomp : DerivedCategory.Q ⋙
        (F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory) ≅
      P.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors E.functor.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e.symm (ComplexShape.up ℤ))
        DerivedCategory.Q
  haveI : (F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory).IsLeftDerivedFunctor
      ecomp.hom (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _ ecomp
  haveI := hL
  have φ : L ≅ F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory :=
    Functor.leftDerivedUnique (F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory) L
      α ecomp.hom (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  have hcomp : IsIso ((F.mapDerivedCategory ⋙ E.functor.mapDerivedCategory).map u) :=
    (NatIso.isIso_map_iff φ u).mp hu
  have hIsoG : IsIso (E.functor.mapDerivedCategory.map (F.mapDerivedCategory.map u)) :=
    hcomp
  -- The derived functor of the equivalence, followed by that of its inverse, is the
  -- identity: both lift the unit isomorphism on complexes.
  have hGG : E.functor.mapDerivedCategory ⋙ E.inverse.mapDerivedCategory ≅
      𝟭 (DerivedCategory B) :=
    Functor.mapDerivedCategoryCompIso E.functor E.inverse ≪≫
      CategoryTheory.Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
        ((E.functor ⋙ E.inverse).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        ((𝟭 B).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        (E.functor ⋙ E.inverse).mapDerivedCategory (𝟭 B).mapDerivedCategory
        (Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso (Iso.refl (E.functor ⋙ E.inverse))
            (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
          Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso E.unitIso.symm
            (ComplexShape.up ℤ)) DerivedCategory.Q) ≪≫
      Functor.mapDerivedCategoryIdIso B
  haveI := hIsoG
  have hcompInv : IsIso ((E.functor.mapDerivedCategory ⋙
      E.inverse.mapDerivedCategory).map (F.mapDerivedCategory.map u)) :=
    E.inverse.mapDerivedCategory.map_isIso _
  have hId : IsIso ((𝟭 (DerivedCategory B)).map (F.mapDerivedCategory.map u)) :=
    (NatIso.isIso_map_iff hGG _).mp hcompInv
  exact hId

/-- Total left derived pullback along a representable étale surjective scheme cover
`g : schemeStack T ⟶ S` reflects isomorphisms in the small-étale derived category of `S`. -/
@[blueprint "etale_derived_isIso_of_etale_surjective_scheme_cover"]
theorem etaleDerived_isIso_of_etaleSurjectiveSchemeCover
    {S : StackInGroupoids.{0}} (hS : IsDeligneMumford S)
    {T : Scheme.{0}} (g : StackInGroupoids.Hom (schemeStack T) S)
    (het : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) g)
    {A B : Db[S]} (u : A ⟶ B)
    (hu : IsIso ((L(E[g,hS,DM[T]])).map u)) :
    IsIso u := by
  let Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj T, g, het⟩
  have hcover : (etaleTopology S.toSchPseudofunctor).CoversTop (fun _ : Unit => Z) := by
    intro Q
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f _
      exact etaleSiteHom_isEtale S hS f
    · intro x
      obtain ⟨W, f, k, z, hz⟩ := atlasOpenChart_site_point_lift (Y := S) Z hsurj Q x
      exact ⟨W, f, ⟨(), ⟨k⟩⟩, ⟨z, hz⟩⟩
  refine derived_isIso_of_slices_isIso (structureSheafCommRing S.toSchPseudofunctor)
    (fun _ : Unit => Z) hcover u ?_
  intro i
  haveI : (normalChartSliceModules hS Z).IsEquivalence :=
    normalChartSliceModules_isEquivalence S hS Z
  letI : Limits.PreservesFiniteLimits
      (SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing S.toSchPseudofunctor)) Z) :=
    (sliceModuleRestriction_exact _ Z).1.1
  letI : Limits.PreservesFiniteColimits
      (SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing S.toSchPseudofunctor)) Z) :=
    (sliceModuleRestriction_exact _ Z).1.2
  letI : (SheafOfModules.overFunctor (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing S.toSchPseudofunctor)) Z).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (sliceModuleRestriction_exact _ Z).1.2
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor))) :=
    inferInstance
  obtain ⟨e⟩ := etaleSchemeChartPullback_sliceIso hS g het
  letI : (Sheaf.modulePullback (structureSheafCommRing S.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hS
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)))).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing S.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hS
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)))).choose
  haveI : ((normalChartSliceModules hS Z).asEquivalence.functor).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  exact isIso_mapDerivedCategory_of_equiv_comp
    (normalChartSliceModules hS Z).asEquivalence e
    (Sheaf.ringedToposTotalLeftPullback_onCochains
      (structureSheafCommRing S.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hS
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)))) u hu

end HodgeAtoms
