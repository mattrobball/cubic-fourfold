module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.two_counits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.flat_restriction_counits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.set_comparison_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.flat_slice_lift_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

/-- The flat realization of finite locally free sheaves on a scheme chart, restricted to the chart, is
the pullback from the étale slice of the étale module of the sheaf, for a suitable comparison of the
chart with the point of the big flat site and suitable chart data. -/
theorem exists_chartData_flatRealization_iso
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v)
    {W : Scheme.{0}} (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
    (hwW : IsRepresentableWith (HoldsViaSome @Etale) wW)
    (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW)) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p : SchemeCharts(X) ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let q : SchemeCharts(X) ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let Z : SchemeCharts(X) := schemeChart wW hwW
    let Y : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj ⟨Over.mk cW, yW⟩
    ∃ (γ : q.obj Z ≅ Y)
      (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj (p.obj Z))) ⟶
        (presheafToSheaf K (Type 1)).obj (yoneda.obj (q.obj Z)))
      (_ : IsIso chartMap)
      (dat : ChartSliceData R T v (p.obj Z) (q.obj Z) chartMap),
      letI : (normalChartSliceModules hDM (p.obj Z)).IsEquivalence :=
        normalChartSliceModules_isEquivalence_general hDM _
      Nonempty ((Scheme.Modules.isFiniteLocallyFree W).ι ⋙ normalChartEtaleModule W ⋙
          (normalChartSliceModules hDM (p.obj Z)).asEquivalence.inverse ⋙
            Sheaf.modulePullback (R.over (p.obj Z)) (T.over (q.obj Z)) dat.vA ≅
        FiniteLocallyFreeSheaf.toQuasicoherent W ⋙
          (flatSlice_vectorModuleRealizationBundle F site Y).functor ⋙
            SheafOfModules.overMap (ringCatSheaf T) γ.hom) := by
  dsimp only
  obtain ⟨d, hd, hdat⟩ :=
    exists_setComparison_functions_chartSliceData F hF hStk site hDM v hv
  obtain ⟨γ, hγ⟩ := exists_zariskiLift_iso_flatSlice F hF hStk site hDM v wW hwW cW yW hyW d hd
  obtain ⟨dat⟩ := Classical.nonempty_pi.mpr hdat
  have hc := flatRestriction_counit_and_quasicoherent F hF hStk site hDM v hv d dat
    (schemeChart wW hwW) (AsSmall.up.obj ⟨Over.mk cW, yW⟩) (AsSmall.up.map γ.hom)
  have hi := hγ (dat (schemeChart wW hwW))
  refine ⟨AsSmall.up.mapIso γ, _, geometricChartComparison_isIso _ _ v.geometric d
    (schemeChart wW hwW), dat (schemeChart wW hwW), ?_⟩
  have : (normalChartSliceModules hDM
      ((inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)).obj
        (schemeChart wW hwW))).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hDM _
  have H := nonempty_pullbacks_iso_of_counit_and_property (FiniteLocallyFreeSheaf.toQuasicoherent W)
    _ _ (normalChartSliceModules hDM _) _ _ hc
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism W))
    (fun N hN => etaleZariskiQcCounitIsIso W N hN) _ _ hi
    (Scheme.Modules.isFiniteLocallyFree W).ι rfl
  exact H

end HodgeAtoms.Stack
