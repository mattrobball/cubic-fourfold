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

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.frame_transfer
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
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

theorem rankData_flatPullback_iff (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (sliceExtension F))))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing (sliceExtension F))) M)
    (r : ℕ) :
    (∃ s : M.LocalGeneratorsData.{1}, s.IsLocallyFreeData ∧ ∀ i, Nonempty ((s.generators i).I ≃ Fin r)) ↔
    (∃ s : ((Sheaf.modulePullback _ _ v).obj M).LocalGeneratorsData.{1}, s.IsLocallyFreeData ∧
      ∀ i, Nonempty ((s.generators i).I ≃ Fin r)) := by
  let p := inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)
  let q := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _)
  obtain ⟨d, hd, dat⟩ := exists_setComparison_functions_chartSliceData F hF hStk site hDM v hv
  have : p.IsCoverDense (etaleTopology (sliceExtension F)) := schemeChart_coverDense _
  refine chartFrames_rankData_iff (R := structureSheafCommRing (sliceExtension F))
    (T := site.structureSheafAsSmall.{0, 1, 1}) p q
    (fun X => coversTop_of_setComparison v.geometric p q d X) ?_ M _ hM
    (fun X _ ι hi => pullback_chart_cofan (dat X).some M ι hi) r
  intro A ha
  obtain ⟨hΓ, -⟩ := hd A
  rw [hΓ]
  suffices Nontrivial (Scheme.Γ.obj (op A.U)) from
    inferInstanceAs (Nontrivial (ULift.{1} (Scheme.Γ.obj (op A.U))))
  by_contra! h
  have hsub : Subsingleton (globalFunctions A.object.V.obj) := by
    refine ⟨fun x y => Subtype.ext (funext fun j => ?_)⟩
    let f : j.1.unop ⟶ A.U := A.chart.hom.hom.app j.1 j.2
    have : Subsingleton (Scheme.Γ.obj j.1) := (Scheme.Γ.map f.op).hom.codomain_trivial
    exact this.elim _ _
  have he := (etaleFunctions_bijective (Y := (StackOver.ofSlice F hF hStk).X) A.object).2
  exact (not_nontrivial_iff_subsingleton.mpr (Function.Surjective.subsingleton he)) ha

end HodgeAtoms.Stack
