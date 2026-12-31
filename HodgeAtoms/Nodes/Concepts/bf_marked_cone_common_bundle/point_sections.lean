module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.big_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.set_comparison_functions
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_point_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.flat_pullback_iso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.directImage_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.adjoint_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.pullback_comparison_iso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.cover_transfer
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.etale_free
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.etale_frame_cover



import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

/-- A map from the big flat pullback of the étale module of a bundle to
its big flat module is invertible if it is surjective on sections at the
big flat images of all scheme charts. -/
theorem isIso_pullback_of_point_sections (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v)
    (E : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X) :
  let M := (SheafOfModules.restrictScalars (structureSheafComparison
    (StackOver.ofSlice F hF hStk).X).hom).obj (stackFiniteLocallyFree_toEtale E)
  let q := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _)
  ∀ t : (Sheaf.modulePullback _ _ v).obj M ⟶ bigFlatModule F hF hStk site E.carrier,
    (∀ A : SchemeChartEtaleObjectData (sliceExtension F),
      Function.Surjective (t.val.app (op (q.obj A)))) → IsIso t := by
  intro M q t hs'
  obtain ⟨d, hd, -⟩ := exists_setComparison_functions_chartSliceData F hF hStk site hDM v hv
  let p := inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)
  have : p.IsCoverDense (etaleTopology (sliceExtension F)) := schemeChart_coverDense _
  have hdat : ∀ A, Nonempty (ChartSliceData (structureSheafCommRing (sliceExtension F))
      (site.structureSheafAsSmall.{0, 1, 1}) v (p.obj A) (q.obj A)
      (geometricChartComparison p q v.geometric d A)) := fun A =>
    haveI := geometricChartComparison_isIso p q v.geometric d A
    chartSliceData_nonempty _ _ v (p.obj A) (q.obj A) (geometricChartComparison p q v.geometric d A)
  obtain ⟨β, -, -, -, hβb⟩ := exists_flatModule_pointSections F hF hStk site
  obtain ⟨I, A, hA, hfr⟩ := exists_schemeChart_frames hDM E
  choose n s hs using hfr
  choose l hl using fun i k => hs' (A i)
    (β E (A i) (stackFiniteLocallyFree_toEtaleSection E (op (A i).object) (s i k)))
  refine isIso_of_pullback_basis t (fun i => (A i).object) (fun i => q.obj (A i))
    (coversTop_of_setComparison v.geometric p q d A hA)
    (fun i => geometricChartComparison p q v.geometric d (A i)) (fun i => hdat (A i)) n
    (fun i => etaleModule_over_iso_free E (A i).object (s i) (hs i))
    l
    fun i W a => ?_
  obtain ⟨b, hb⟩ := hβb E (A i) (n i) (s i) (fun x φ => hs i _ x φ) W a
  exact ⟨b, fun k => (hb k).trans (congrArg
    ((bigFlatModule F hF hStk site E.carrier).val.map a.op) (hl i k).symm)⟩

end HodgeAtoms.Stack
