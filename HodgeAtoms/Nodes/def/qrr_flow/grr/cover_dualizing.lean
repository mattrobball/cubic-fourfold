module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_lines
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_untwist
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_moving_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_chart_line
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

/-- The ambient curve of a cover has a line bundle which is the bundle of relative differentials
where the curve is smooth, and which restricts on the curve over the stable maps to `F` to the
cotangent line at the extra marking, twisted by the other markings. -/
theorem qrrFlowGRRCover_dualizing {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1}
    {σ : ∀ i : Fin (n+1), ForgettingMarkedSection F (n+1) β stable i}
    (Λ : QrrFlowGRRDualizingLine F (n+1) β stable σ) {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) [LocallyOfFinitePresentation c.ambientProj.left] :
    ∃ ω : c.ambientCurve.left.Modules, IsFiniteLocallyFreeOfRank.{0, 0, 0} ω 1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj ω ≅
        (Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj
          Ω(c.ambientProj.left)) ∧
      ∃ B : StackFiniteLocallyFreeModule h(c.curve).X, (∀ x t, (B.pullback x).rank t = 1) ∧
        QrrFlowGRRPullbackLine c.map c.hcurve hM(F,n+2,β) ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison M(F,n+2,β).X).inv).obj (Λ.line 0)) B ∧
        Nonempty ((B.pullback ⟨c.curve.left, ⟨⟨𝟙 c.curve.left⟩⟩⟩).obj ≅
          (Scheme.Modules.pullback c.incCurve.left).obj ω) := by
  have : PrestableFamily c.proj.left := qrrFlowGRRCover_prestable c
  obtain ⟨ω, hω, hsmooth, ⟨hres⟩⟩ := qrrFlowGRRCover_omegaComparison c
  let hX := (hM(F,n+2,β)).1
  obtain ⟨E, hr, ⟨eE⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hX _ 1
    (etaleModuleHasRank_one_of_isInvertible _ (hMInv := Λ.invertible 0))
  refine ⟨ω, hω, hsmooth, stackFiniteLocallyFree_pullback c.map.left E,
    stackFiniteLocallyFree_pullback_rank c.map.left E 1 hr,
    ⟨⟨(stackFiniteLocallyFree_toEtale_pullback_iso c.map.left hX c.hcurve.1 E).some.symm ≪≫
      rationalSectionPullbackTarget_mapIso c.map.left c.hcurve.1 hX eE⟩⟩, ?_⟩
  have := c.closed
  have := c.smoothBase
  have : LocallyOfFiniteType c.base.hom := by
    rw [← Over.w c.incBase]
    infer_instance
  obtain ⟨P, a, cart, h⟩ := qrrCover_chartLine Λ 0 c.base c.chart E hr eE
  have : PrestableFamily P.toBase := P.prestableFamily
  have sq := c.square
  rw [c.stackProj_left] at sq
  exact ⟨(qrrCover_omegaTransport sq cart E h).some ≪≫ hres.symm⟩

end HodgeAtoms
