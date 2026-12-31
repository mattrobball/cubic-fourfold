module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_lines
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_untwist
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_marking_trivial
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_marked_model
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_prestable
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
/-! # The dualizing bundle of the ambient curve of a scheme cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)
local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

attribute [local instance] CategoryTheory.uliftCategory

theorem qrrCover_movingLine (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))
    (C : Over B₀) (hX : IsDeligneMumford M(F,n+1,β).X)
    (p : StableMapMarkedCotangentPresentation F (n+1) β hX)
    (L : StackInGroupoids.Hom (schemeStack C.left) M(F,n+1,β).X) :
    letI := degreeStableMapProperty_isClosed F (n+1) β
    ∀ η : (degreeStableMapProperty F (n+1) β).fullsubcategory.obj ⟨op C⟩,
      Nonempty ((L.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk
          (F := (degreeStableMapProperty F (n+1) β).fullsubcategory) C.hom η) →
      Nonempty (rationalSectionPullbackTarget L (schemeStack_isDeligneMumford C.left)
        hX
        (stableMapPsiPowerCotangentModule F (n+1) β hX
          p 0) ≅
        (SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack C.left)).inv).obj
          ((normalChartEtaleModule C.left).obj
            (HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine η.obj.of.obj.curve.toBase
              (η.obj.of.obj.curve.marking 0)))) := by
  intro η hval
  let Q := η.obj.of.obj.curve
  let hC := schemeStack_isDeligneMumford C.left
  refine (stableMap_curve_twoCartesian_and_section F (n+1) β C hX p L η hval).elim fun g hg => ?_
  have u := section_pullback_cotangent p 0 hC (schemeStack_isDeligneMumford Q.total)
    L (schemeStackMap Q.toBase) g hg.1 (schemeStackMap (Q.marking 0)) (hg.2 0).some
  have v := stackSectionCotangent_iso_normalChartEtaleModule Q.toBase (Q.marking 0)
  refine ⟨u.some ≪≫ ?_⟩
  exact (SheafOfModules.restrictScalars.{1}
    (structureSheafComparison (schemeStack C.left)).inv).mapIso v.some

end HodgeAtoms
