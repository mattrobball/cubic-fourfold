module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeColimits
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackULift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCoversTop
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_zariski_presheaf_lift_iso_direct_image
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_lift_has_rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_lift_slice_presheaf

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite HodgeAtoms.SchemeEtaleZariski
  _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false in
/-- Chart frames on the small étale site of a scheme: if the Zariski restriction of a
quasi-coherent module `G` on the small étale site of a Deligne–Mumford stack `Y` along a
representable étale chart `x : h_T ⟶ Y` is a finite locally free sheaf `GU` of constant rank
`ρ`, then the ordinary étale pullback of `G` along `x` admits rank-`ρ` locally free frames. -/
theorem etalePullback_hasRank_of_chartRestriction {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (ρ : ℕ)
    (hG : SheafOfModules.isQuasicoherent (structureSheaf Y.toSchPseudofunctor) G)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (GU : FiniteLocallyFreeSheaf T) (hGUrank : ∀ p : T, GU.rank p = ρ)
    (hGU : Nonempty (Stacks.SheafOfModules.uliftFunctor.{u, u, u, u, u + 1}.obj GU.obj ≅
      (zariskiRestriction Y.toSchPseudofunctor T x hx).obj G)) :
    ∃ q : (projectiveBundleTestEtalePullback hY G x).LocalGeneratorsData.{u + 1, u + 1, u + 1, u + 1},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ) := by
  classical
  let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj T, v := x, isEtale := hx }
  let E := projectiveBundleTestEtalePullback hY G x
  haveI : G.IsQuasicoherent := hG
  have hr : ((SheafOfModules.restrictScalars
      (structureSheafComparison Y).hom).obj G).IsQuasicoherent :=
    isQuasicoherent_restrictScalars_of_iso (structureSheafComparison Y) hG
  haveI := hr
  haveI := etaleSite_hasPullbacks Y.toSchPseudofunctor
  haveI := etaleSite_hasBinaryProducts Y hY
  haveI : ∀ X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      HasSheafify ((etaleTopology Y.toSchPseudofunctor).over X) AddCommGrpCat.{u + 1} :=
    fun X => by infer_instance
  haveI : ∀ X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      ((etaleTopology Y.toSchPseudofunctor).over X).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun X => by infer_instance
  haveI : ∀ (X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (W : Over X),
      HasSheafify (((etaleTopology Y.toSchPseudofunctor).over X).over W)
        AddCommGrpCat.{u + 1} :=
    fun X W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (W : Over X),
      (((etaleTopology Y.toSchPseudofunctor).over X).over W).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun X W => by infer_instance
  have hGslice : ((SheafOfModules.overFunctor
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Z).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison Y).hom).obj G)).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_over _ Z
  obtain ⟨eSlice⟩ := projectiveBundleTestEtalePullback_sliceComparison hY G x hx
  dsimp only at eSlice
  have hEtransport := (normalChartSliceModules_isQuasicoherent_iff hY Z _).mp hGslice
  have hEqc : E.IsQuasicoherent :=
    CategoryTheory.ObjectProperty.prop_of_iso _ eSlice.symm hEtransport
  haveI : GU.obj.IsLocallyFree := GU.property.1
  haveI : GU.obj.IsFinitePresentation := GU.property.2
  obtain ⟨q0, hq0, hq0fin⟩ :=
    SheafOfModules.IsLocallyFree.exists_isLocallyFreeData_isFiniteType GU.obj
  haveI := hq0
  let q1 : GU.obj.LocalGeneratorsData.{u} :=
    { I := {i : q0.I // ∃ x : T, x ∈ q0.X i}
      X := fun i => q0.X i.val
      coversTop := Stacks.StalkFreeBridge.coversTop_subtype_nonempty q0.X q0.coversTop
      generators := fun i => q0.generators i.val }
  have hq1 : q1.IsLocallyFreeData := ⟨fun i => hq0.isIso i.val⟩
  haveI := hq1
  have hrank1 : ∀ i, Nonempty ((q1.generators i).I ≃ Fin ρ) := by
    intro i
    obtain ⟨x, hx⟩ := i.property
    haveI : Finite (q1.generators i).I := (hq0fin.isFiniteType i.val).finite
    haveI : Fintype (q1.generators i).I := Fintype.ofFinite _
    haveI : IsIso (q0.generators i.val).π := hq0.isIso i.val
    have hcard : Fintype.card (q1.generators i).I = ρ := by
      rw [Fintype.card_eq_nat_card]
      exact (FiniteLocallyFreeSheaf.rank_apply_eq_natCard GU hx
        (q0.generators i.val)).symm.trans (hGUrank x)
    exact ⟨Fintype.equivFinOfCardEq hcard⟩
  obtain ⟨q2, hq2, hq2fin, hrank2⟩ := nativeLift_hasRank_of_hasRank T GU ρ q1 hq1
    (fun i => (hq0fin.isFiniteType i.val).finite) hrank1
  haveI := hq2
  haveI := hq2fin
  obtain ⟨f, -, -, -, hTrans⟩ :=
    StacksBridge.ringedToposModulePullback_finiteLocallyFreeData_of_isFiniteLocallyFreeOnSite
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism T) ((nativeZariskiModuleLift T).obj GU.obj)
      q2 hq2 ρ hrank2
  obtain ⟨qE0, hqE0, hrankE0⟩ := hTrans
    (Stacks.AlgebraicGeometry.RingedToposHom.isFiniteLocallyFreeOnSite_pullbackModules f _
      (Stacks.SheafOfModules.isFiniteLocallyFreeOnSite_of_isFiniteLocallyFree _
        ⟨q2, hq2, hq2fin⟩))
  haveI := hqE0
  -- The direct image of `E` is the native lift of `GU`.
  have hMpresh : uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj GU.obj.val ≅
      ((zariskiRestriction (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison (schemeStack T)).inv).obj E)).val := by
    have hchartRestriction := (projectiveBundleTestModuleLarge_chartRestriction hY G x hx).some
    exact eqToIso rfl ≪≫ (SheafOfModules.forget _).mapIso hGU.some ≪≫
      hchartRestriction.symm ≪≫
      eqToIso (congrArg SheafOfModules.val (projectiveBundleTestModuleLarge_eq hY G x))
  have eDI := (nativeZariskiPresheafLift_iso_directImage E GU.obj hMpresh).some
  have eDIsh : (nativeZariskiModuleLift T).obj GU.obj ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj E :=
    eqToIso (nativeZariskiModuleLift_obj T GU.obj) ≪≫
      (PresheafOfModules.sheafification (𝟙 _)).mapIso eDI ≪≫
      TauCeti.SheafOfModules.sheafificationIso _ _
  have hcounit : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism T)).counit.app E) :=
    etaleZariskiQcCounitIsIso T E hEqc
  have eE : E ≅ (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism T)).obj
        ((nativeZariskiModuleLift T).obj GU.obj) :=
    (asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism T)).counit.app E)).symm ≪≫
      (Sheaf.modulePullback _ _ (etaleZariskiRingedToposMorphism T)).mapIso eDIsh.symm
  let qE : E.LocalGeneratorsData.{u + 1} := qE0.ofIsIso eE.symm.hom
  have hqE : qE.IsLocallyFreeData := inferInstance
  refine ⟨qE, hqE, fun i => ?_⟩
  have cast_I (U V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (h : U = V) (G' : (E.over U).GeneratingSections) :
      (cast (congrArg (fun X => (E.over X).GeneratingSections) h) G').I = G'.I := by
    cases h
    rfl
  have hgenI : (qE.generators i).I =
      (qE0.generators ((qE0.ofIsIso_I eE.symm.hom).mp i)).I :=
    (congrArg SheafOfModules.GeneratingSections.I
      (qE0.ofIsIso_generators eE.symm.hom i)).trans
      (cast_I _ _ (congrFun (qE0.ofIsIso_X eE.symm.hom) i).symm _)
  exact ⟨Equiv.cast hgenI |>.trans (hrankE0 _).some⟩


end HodgeAtoms.Stack
