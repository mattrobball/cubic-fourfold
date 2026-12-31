module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.bigFlatSite
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.gradingHypotheses
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.def.chow.represented_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childA_dualModules
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childC_coneDimension
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.coneDimension_quotientPart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.presentationCompatibleSubconeInclusion
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart_fields

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory


variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)



/-- A full global cone witness exists for a presented relative perfect obstruction theory. -/
@[blueprint "relative_behrend_fantechi_cone_presentation"]
theorem relativeBehrendFantechiConePresentation
    {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (h : E.ConeHypotheses hX hB p r₁ r₀) :
    Nonempty (BehrendFantechiConeWitness hX hB p E r₁ r₀) := by
  obtain ⟨M₁, M₀, δ, dualIso₀, dualIso₁, dualIsoEq, hM₁rank, hM₀rank⟩ :=
    dualModulesOfEtaleRanks X hX.1 (E.resolution.d (-1) 0) h.ranks.1 h.ranks.2
  obtain ⟨V₁⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r₁ M₁ hM₁rank
  obtain ⟨V₀⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r₀ M₀ hM₀rank
  obtain ⟨Q, hQeq⟩ := behrendFantechiQuotientPart_exists_over X hX.1 M₀ M₁ δ V₁
  obtain ⟨cone, hp, hreal⟩ := realizedCone_of_slicePresentation hX hB p E h M₁ M₀ δ
    dualIso₀ dualIso₁ dualIsoEq V₁ Q hQeq
  obtain ⟨r, ⟨sqAt⟩⟩ := cartier_inverseImage_isTwoCartesian Q.quotient cone.subcone
  obtain ⟨toX, htoXleft, htrans⟩ := translationQuotient_of_quotientPart hX.1 M₀ M₁ δ V₁ Q hQeq
  refine ⟨{
    presentation := {
      ambient := Q.ambient, cone := cone, bundle := Q.bundle,
      bundleDM := quotientPart_bundleDM hX V₁ Q, quotient := Q.quotient,
      projection := Q.projection,
      projectionFlat := quotientPart_projectionFlat hX V₁ Q,
      projectionDim := quotientPart_projectionDim hX V₁ Q,
      obstructionRanks := h.ranks,
      homotopy := quotientPart_homotopy hX V₁ Q (b + (r₀ : ℤ) - (r₁ : ℤ)),
      coneProjectionAgreement := quotientPart_coneProjectionAgreement hX V₁ Q cone hp,
      translationQuotient := ⟨toX, htoXleft.trans hp.symm, htrans⟩,
      chartwiseNormalCone := chartwiseNormalCone_of_realized hX.1 hB.1 p E M₁ M₀ δ
        V₁ Q hQeq cone hp hreal },
    M₁ := M₁, M₀ := M₀, δ := δ, V₁ := V₁, V₀ := V₀,
    bundleEq := Q.bundleEq, projectionEq := Q.projectionEq,
    dualIso₀ := dualIso₀, dualIso₁ := dualIso₁, dualIsoEq := dualIsoEq,
    quotientChartMap := Q.quotientChartMap,
    quotientTrivialization := Q.quotientTrivialization,
    quotientRestriction := Q.quotientRestriction,
    quotientChartEquiv := Q.quotientChartEquiv,
    quotientChartSections := Q.quotientChartSections,
    quotientHeQ := quotientPart_quotientHeQ_iso hX V₁ Q cone hp,
    quotientSectionProjection := Q.quotientSectionProjection,
    quotientTriangle := quotientPart_quotientTriangle_iso hX V₁ Q cone hp,
    quotientCommutation := Q.quotientCommutation,
    quotientUniversalSection := Q.quotientUniversalSection,
    quotientCommutationLaw := quotientPart_quotientCommutationLaw hX V₁ Q cone hp,
    geometry := h, realizesMorphism := hreal,
    conePullbackMap := r.left,
    conePullbackSquare := sqAt.square, conePullbackApex := sqAt.apex_eq,
    conePullbackFst := sqAt.fst_heq, conePullbackSnd := sqAt.snd_heq,
    coneDimension := quotientPart_inverseImage_hasDimensionAt X hX.1 M₁ M₀ δ V₁ V₀ Q
      cone.subcone (coneDimension_of_realized hX hB p E h M₁ M₀ δ V₁ Q hQeq cone hp hreal) }⟩

end HodgeAtoms.Stack
