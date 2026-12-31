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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.compatible_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data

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

/-- The canonical morphism from the big flat to the small étale ringed topos has a comparison of the
sets of sections on scheme charts that carries the structure map to the usual functions; and there is
chart data for it at every chart. -/
theorem exists_setComparison_functions_chartSliceData
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p : SchemeCharts(X) ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let q : SchemeCharts(X) ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    ∃ d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op,
      (∀ (A : SchemeCharts(X)), ∃ hΓ : T.obj.obj (op (q.obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
        ∀ s : globalFunctions A.object.V.obj,
          (eqToHom hΓ).hom ((d.hom.app ((sheafCompose K (forget CommRingCat)).obj T)).app (op A)
            (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction v.geometric).homEquiv
              R T v.structureMap).hom.app (op A.object)
                ((toSheafify J (structurePresheaf X)).app (op A.object) s))) =
          ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
            (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))) ∧
      ∀ Z : SchemeCharts(X), Nonempty (ChartSliceData R T v (p.obj Z) (q.obj Z)
        (geometricChartComparison p q v.geometric d Z)) := by
  obtain ⟨d₀, r, hr⟩ :=
    isCanonicalBigFlatToSmallEtaleRingedTopos_structure F hF hStk site hDM v hv
  intro X J R T K p q
  obtain ⟨d, hd⟩ := exists_compatible_setComparison v.geometric p q d₀ r
  refine ⟨d, fun A => ?_, fun Z => ?_⟩
  · obtain ⟨hΓ, h⟩ := hr A
    exact ⟨hΓ, fun s => (congrArg (eqToHom hΓ).hom (hd T A _).symm).trans (h s)⟩
  · have := geometricChartComparison_isIso p q v.geometric d Z
    exact chartSliceData_nonempty R T v (p.obj Z) (q.obj Z)
      (geometricChartComparison p q v.geometric d Z)

end HodgeAtoms.Stack
