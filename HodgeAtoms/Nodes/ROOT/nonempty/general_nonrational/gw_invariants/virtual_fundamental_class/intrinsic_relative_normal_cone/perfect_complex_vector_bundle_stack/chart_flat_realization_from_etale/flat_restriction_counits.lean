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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift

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

/-- On the slice over a scheme chart, the restriction of the flat realization of a finite locally free
sheaf on a scheme `V` with a point of the slice is the pullback of its direct image from the big flat
slice to the étale slice; that direct image, moved to the étale site of the chart, is quasi-coherent. -/
theorem flatRestriction_counit_and_quasicoherent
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
    ∀ (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (dat : ∀ Z : SchemeCharts(X), ChartSliceData R T v (p.obj Z) (q.obj Z)
        (geometricChartComparison p q v.geometric d Z))
      (Z : SchemeCharts(X)) (Y : AsSmall.{1} F.CoGrothendieck) (γ : q.obj Z ⟶ Y)
      (E : FiniteLocallyFreeSheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj Y).base.left),
      let N := (SheafOfModules.overMap (ringCatSheaf T) γ).obj
        ((flatSlice_vectorModuleRealizationBundle F site Y).functor.obj
          ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj E))
      IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over (p.obj Z)) (T.over (q.obj Z))
        (dat Z).vA).app N) ∧
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace (p.obj Z).V).toSchPseudofunctor))
        ((normalChartSliceModules hDM (p.obj Z)).obj ((Sheaf.moduleDirectImage (dat Z).vA).obj N)) := by
  intro X J R T K p q d dat Z Y γ E N
  have : ∀ T' : Over S, IsGroupoid (F.obj ⟨op T'⟩) := fun T' => hF _
  obtain ⟨bc, -⟩ := flatSlice_vectorModuleBaseChange F site γ
  let e := bc.app E
  let E' := (FiniteLocallyFreeSheaf.pullback (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F).map γ).left).obj E
  have h₁ := chartCounit_isIso_of_canonical F hF hStk site hDM v hv d Z (dat Z) E'
  have h₂ := chartEtaleRealizationFlf_of_canonical F hF hStk site hDM v hv d Z dat E'
  constructor
  · exact (NatTrans.isIso_app_iff_of_iso
      (Sheaf.modulePullbackDirectImageCounit (R.over (p.obj Z)) (T.over (q.obj Z)) (dat Z).vA) e).mp h₁
  · have h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over (p.obj Z)))
        ((Sheaf.moduleDirectImage (dat Z).vA).obj N) :=
      ObjectProperty.prop_of_iso _ ((Sheaf.moduleDirectImage (dat Z).vA).mapIso e) h₂
    have h₄ := (normalChartSliceModules_flf_and_equiv (StackOver.ofSlice F hF hStk).X hDM
      (p.obj Z)).1 _ h₃
    have : ((normalChartSliceModules hDM (p.obj Z)).obj
      ((Sheaf.moduleDirectImage (dat Z).vA).obj N)).IsFinitePresentation := h₄.2
    exact (inferInstance : ((normalChartSliceModules hDM (p.obj Z)).obj
      ((Sheaf.moduleDirectImage (dat Z).vA).obj N)).IsQuasicoherent)

end HodgeAtoms.Stack
