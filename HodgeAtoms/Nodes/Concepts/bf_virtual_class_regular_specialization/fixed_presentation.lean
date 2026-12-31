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

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_same_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.realization_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_transport

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory


/-- The frame criterion can be imposed for a prescribed dual presentation.
This permits a presentation pulled back from the other side of a square. -/
theorem regularSpecialization_fixedPresentation
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale W.M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale W.M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap W.δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor)))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨W.V₁.total, W.V₁.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk W.V₁.proj rfl
    let h := W.bundle_geometry hX hB p E
    let a := b + (r₀ : ℤ) - r₁
    ∃ (C : ClosedSubstack V.X),
      rationalChowFlatPullback h.1 hX π h.2.1 r₁ h.2.2.1 a
        (behrendFantechiVirtualClass hX hB p E W) =
          closedSubstackFundamentalChowClass V h.1 C (a + (r₁ : ℤ)) ∧
      (∀ x : GeometricPoint (C.toStackOver V).X, HasDimensionAt (C.toStackOver V) x (b + (r₀ : ℤ))) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → W.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential (P.iso.hom ≫ E.morphism) W.M₁ b₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : W.V₁.total.toSchPseudofunctor.CoGrothendieck),
        C.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve W.δ Good ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) (W.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  intro V π hV a
  let M₁ := W.M₁
  let M₀ := W.M₀
  let δ := W.δ
  let V₁ := W.V₁
  let V₀ := W.V₀
  have h := W.geometry
  obtain ⟨Q, hQeq⟩ := behrendFantechiQuotientPart_exists_over X hX.1 M₀ M₁ δ V₁
  obtain ⟨cone, hp, hreal, crit⟩ := exists_realizedCone_pointCriterion hX hB p E h M₁ M₀ δ
    P.differential P.neg_locallyFree P.zero_locallyFree P.iso _ rfl b₀ b₁ hb V₁ Q hQeq
  obtain ⟨G, hG, hπ, hC⟩ := openRestriction_coneWitness_of_realizedCone hX hB p E h
    M₁ M₀ δ W.dualIso₀ W.dualIso₁ W.dualIsoEq V₁ V₀ Q hQeq cone hp hreal
  let C := cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left
  have tr : ∀ (Y : StackOver (Spec (CommRingCat.of K))) (e : Q.bundle = Y),
      let D := cone.subcone.inverseImage (e ▸ Q.quotient : StackOver.Hom Y Q.ambient).left
      HEq (cone.subcone.inverseImage Q.quotient.left) D ∧
      ∀ x : GeometricPoint (D.toStackOver Y).X, HasDimensionAt (D.toStackOver Y) x (b + (r₀ : ℤ)) := by
    intro Y e
    cases e
    exact ⟨HEq.rfl, quotientPart_inverseImage_hasDimensionAt X hX.1 M₁ M₀ δ V₁ V₀ Q
      cone.subcone (coneDimension_of_realized hX hB p E h M₁ M₀ δ V₁ Q hQeq cone hp hreal)⟩
  refine ⟨C, ?_, (tr V Q.bundleEq).2, crit⟩
  · rw [behrendFantechiVirtualClass_sameArrow hX hB p E W G]
    obtain ⟨hu, hf, hd, _⟩ := G.bundle_geometry hX hB p E
    rw [behrendFantechiVirtualClass_eq_coneChart hX hB p E G hu hf hd]
    let U : StackOver (Spec (CommRingCat.of K)) := ⟨G.V₁.total, G.V₁.proj.vcomp X.toBase⟩
    let q : StackOver.Hom U X := Over.homMk G.V₁.proj rfl
    let A := cast (congrArg (fun Y : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Y.X)
      G.bundleEq) (G.presentation.cone.subcone.inverseImage G.presentation.quotient.left)
    have hUV : U = V := G.bundleEq.symm.trans (hG.trans Q.bundleEq)
    have he : HEq q π := by
      exact (heq_of_eqRec_hom_eq G.bundleEq _ _ G.projectionEq).symm.trans
        (hπ.trans (heq_of_eqRec_hom_eq Q.bundleEq _ _ Q.projectionEq))
    have hc : HEq A C := by
      refine (cast_heq _ _).trans (hC.trans ?_)
      exact (tr V Q.bundleEq).1
    have hh := rationalChowFlatPullback_rationalChowZeroSectionGysin X hX r₁ G.M₁ G.V₁
      hu hf hd a (closedSubstackFundamentalChowClass U hu A (a + (r₁ : ℤ)))
    suffices ∀ (U : StackOver (Spec (CommRingCat.of K))) (q : StackOver.Hom U X)
        (A : ClosedSubstack U.X) (hu : IsSeparatedDMFiniteType U)
        (hf : IsFlatMorphismDMStacks q.left) (hd : IsPureRelativeDimensionDMStacks q.left r₁)
        (z : rationalChowGroup X.X a), U = V → HEq q π → HEq A C →
        rationalChowFlatPullback hu hX q hf r₁ hd a z =
          closedSubstackFundamentalChowClass U hu A (a + (r₁ : ℤ)) →
        rationalChowFlatPullback hV.1 hX π hV.2.1 r₁ hV.2.2.1 a z =
          closedSubstackFundamentalChowClass V hV.1 C (a + (r₁ : ℤ)) from
      this U q A hu hf hd _ hUV he hc hh
    rintro U q A hu hf hd z rfl he hc
    cases he
    cases hc
    exact id

end HodgeAtoms.Stack
