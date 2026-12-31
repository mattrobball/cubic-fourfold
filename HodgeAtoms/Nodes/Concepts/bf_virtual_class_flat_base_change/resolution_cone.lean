module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.realized_cones_match
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone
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


/-- On the original bundle, use the resolution differential and the given dual
identification to cut a cone computing the same virtual class. -/
theorem coneSpecialization_resolutionCone
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (ι : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) (E.resolution.d (-1) 0) (by decide)) ≅
      DerivedCategory.Q.obj E.resolution) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨W.V₁.total, W.V₁.proj.vcomp X.toBase⟩
    ∃ D : ClosedSubstack W.V₁.total,
      behrendFantechiVirtualClass hX hB p E W =
        coneChartZeroSectionClass X hX r₁ W.M₁ W.V₁ W.bundle_geometry.1
          W.bundle_geometry.2.1 W.bundle_geometry.2.2.1 D (b + (r₀ : ℤ) - r₁) ∧
      (∀ x : GeometricPoint (D.toStackOver V).X, HasDimensionAt (D.toStackOver V) x (b + (r₀ : ℤ))) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → W.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0) (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : W.V₁.total.toSchPseudofunctor.CoGrothendieck),
        D.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve W.δ Good ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) (W.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  intro V
  let M₁ := W.M₁
  let M₀ := W.M₀
  let δ := W.δ
  let V₁ := W.V₁
  let V₀ := W.V₀
  have h := W.geometry
  obtain ⟨Q, hQeq⟩ := behrendFantechiQuotientPart_exists_over X hX.1 M₀ M₁ δ V₁
  obtain ⟨cone, hp, hreal, crit⟩ := exists_realizedCone_pointCriterion hX hB p E h M₁ M₀ δ
    (E.resolution.d (-1) 0) E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero ι _ rfl W.dualIso₀ W.dualIso₁ W.dualIsoEq V₁ Q hQeq
  obtain ⟨r, ⟨sqAt⟩⟩ := cartier_inverseImage_isTwoCartesian Q.quotient cone.subcone
  obtain ⟨toX, htoXleft, htrans⟩ := translationQuotient_of_quotientPart hX.1 M₀ M₁ δ V₁ Q hQeq
  let G : BehrendFantechiConeWitness hX hB p E r₁ r₀ := {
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
      cone.subcone (coneDimension_of_realized hX hB p E h M₁ M₀ δ V₁ Q hQeq cone hp hreal) }
  have same : behrendFantechiVirtualClass hX hB p E W = behrendFantechiVirtualClass hX hB p E G := by
    exact behrendFantechiVirtualClass_presentationIndependence hX hB p E E W G (Iso.refl _)
      (by
        rw [Iso.refl_hom, Category.id_comp,
          dmCotangentIdentitySquareIso_self hX.1 hB.1 p.left E.presentation]
        exact (Category.comp_id E.morphism).symm) rfl
  refine ⟨_, same.trans (behrendFantechiVirtualClass_eq_coneChart hX hB p E G
    W.bundle_geometry.1 W.bundle_geometry.2.1 W.bundle_geometry.2.2.1), G.bundle_geometry.2.2.2, ?_⟩
  rw [HodgeAtoms.cast_closedSubstack_inverseImage G.bundleEq G.presentation.quotient G.presentation.cone.subcone]
  exact crit

end HodgeAtoms.Stack
