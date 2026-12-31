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

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_presentation

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory


/-- Choose a chart-controlled representative of the pulled back virtual class
in the original bundle, keeping both modules and their differential fixed. -/
theorem regularSpecialization_chartRepresentative
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨W.V₁.total, W.V₁.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk W.V₁.proj rfl
    let h := W.bundle_geometry hX hB p E
    let a := b + (r₀ : ℤ) - r₁
    ∃ (C : ClosedSubstack V.X),
      rationalChowFlatPullback h.1 hX π h.2.1 r₁ h.2.2.1 a
        (behrendFantechiVirtualClass hX hB p E W) =
          closedSubstackFundamentalChowClass V h.1 C (a + (r₁ : ℤ)) ∧
      (∀ x : GeometricPoint (C.toStackOver V).X, HasDimensionAt (C.toStackOver V) x (b + (r₀ : ℤ))) ∧
      ∃ (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale W.M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale W.M₁) ≅ P.neg.dual),
      (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap W.δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))) ∧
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
  obtain ⟨P, b₀, b₁, hb⟩ := exists_presentation_withDual hX hB p E W.M₁ W.M₀ W.δ
    W.dualIso₀ W.dualIso₁ W.dualIsoEq
  obtain ⟨C, hc, hd, hcrit⟩ := regularSpecialization_fixedPresentation hX hB p E W P b₀ b₁ hb
  exact ⟨C, hc, hd, P, b₀, b₁, hb, hcrit⟩

end HodgeAtoms.Stack
