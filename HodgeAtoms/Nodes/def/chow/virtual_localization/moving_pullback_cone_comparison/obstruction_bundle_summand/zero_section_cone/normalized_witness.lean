module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.realized_cones_match
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.with_dual.api
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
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

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory


/-- One can choose a witness whose bundle chart is a prescribed total space of the bundle of a given
witness, and whose cone is tested by every covering family of conormal frames for a fixed dual
presentation. -/
theorem exists_normalizedConeWitness_of_totalSpace
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ W.M₁)
    (Std : ∀ M : StackFiniteLocallyFreeModule X.X,
      AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M → Prop) (hV : Std W.M₁ V₁) :
    ∃ (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale G.M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale G.M₁) ≅ P.neg.dual),
      Std G.M₁ G.V₁ ∧
      (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap G.δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → G.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential (P.iso.hom ≫ E.morphism) G.M₁ b₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : G.V₁.total.toSchPseudofunctor.CoGrothendieck),
        (G.presentation.cone.subcone.inverseImage (G.bundleEq ▸ G.presentation.quotient).left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve G.δ Good ((Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj y) (G.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  let M₁ := W.M₁
  let M₀ := W.M₀
  let δ := W.δ
  let V₀ := W.V₀
  have h := W.geometry
  obtain ⟨Q, hQeq⟩ := behrendFantechiQuotientPart_exists_over X hX.1 M₀ M₁ δ V₁
  obtain ⟨P, b₀, b₁, hb⟩ := exists_presentation_withDual hX hB p E M₁ M₀ δ
    W.dualIso₀ W.dualIso₁ W.dualIsoEq
  obtain ⟨cone, hp, hreal, crit⟩ := exists_realizedCone_pointCriterion hX hB p E h M₁ M₀ δ
    P.differential P.neg_locallyFree P.zero_locallyFree P.iso _ rfl b₀ b₁ hb V₁ Q hQeq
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
    dualIso₀ := W.dualIso₀, dualIso₁ := W.dualIso₁, dualIsoEq := W.dualIsoEq,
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
      cone.subcone (coneDimension_of_realized hX hB p E h M₁ M₀ δ V₁ Q hQeq cone hp hreal) },
    P, b₀, b₁, hV, hb, crit⟩

end HodgeAtoms.Stack
