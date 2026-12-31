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

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.point_sections
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_unit

import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact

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

/-- For the canonical morphism from the big flat site of a Deligne–Mumford
slice to its small étale site the adjunction unit is an isomorphism on
the étale module of every finite locally free bundle on the slice. -/
theorem isIso_unit_flatPullback_bundle (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v)
    (E : StackFiniteLocallyFreeModule (StackOver.ofSlice F hF hStk).X) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _ v).unit.app
      ((SheafOfModules.restrictScalars (structureSheafComparison
        (StackOver.ofSlice F hF hStk).X).hom).obj (stackFiniteLocallyFree_toEtale E))) := by
  let M := (SheafOfModules.restrictScalars (structureSheafComparison
    (StackOver.ofSlice F hF hStk).X).hom).obj (stackFiniteLocallyFree_toEtale E)
  let p := inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)
  let q := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _)
  obtain ⟨d, hd, -⟩ := exists_setComparison_functions_chartSliceData F hF hStk site hDM v hv
  have : p.IsCoverDense (etaleTopology (sliceExtension F)) := schemeChart_coverDense _
  obtain ⟨β, hβr, -, hβs, -⟩ := exists_flatModule_pointSections F hF hStk site
  refine bijective_unit_of_chart_sections v p q d M (bigFlatModule F hF hStk site E.carrier)
    (β E) (fun f m => hβr E f m) ?_ (isIso_pullback_of_point_sections F hF hStk site hDM v hv E) ?_
  case refine_2 =>
    intro Y f hb
    have : Mono f := mono_of_forall_affineEtaleChart hDM f fun A => (hb A.toSchemeChartEtaleObjectData).1
    have : Epi f := epi_of_forall_affineEtaleChart hDM f fun A => (hb A.toSchemeChartEtaleObjectData).2
    exact isIso_of_mono_of_epi f
  intro A r m
  obtain ⟨a, rfl⟩ := (etaleFunctions_bijective (Y := (StackOver.ofSlice F hF hStk).X) A.object).2 r
  obtain ⟨hΓ, hval⟩ := hd A
  refine (hβs E A hΓ a m).trans ?_
  exact congrArg (fun z : (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1})).obj.obj
    (op (q.obj A)) => z • β E A m) (eqToHom_symm_apply_of_eq hΓ (hval a))

end HodgeAtoms.Stack
