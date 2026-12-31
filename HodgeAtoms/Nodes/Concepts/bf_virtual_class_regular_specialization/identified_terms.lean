module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.exists_through
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.closed_substack
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.with_dual.api

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_presentation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- State the frame criterion in identified dual modules without transporting
each individual section of either module. -/
theorem regularSpecialization_identifiedTerms
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (N₁ N₀ : StackFiniteLocallyFreeModule X.X) (δ : N₀.carrier ⟶ N₁.carrier)
    (h₁ : W.M₁ = N₁) (h₀ : W.M₀ = N₀) (hδ : HEq W.δ δ)
    {Y₁ Y₀ : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.X.toSchPseudofunctor))}
    (d : Y₁ ⟶ Y₀)
    (hneg : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.X.toSchPseudofunctor)) Y₁)
    (hzero : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.X.toSchPseudofunctor)) Y₀)
    (ι : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
      (i₀ := -1) (i₁ := 0) d (by decide)) ≅ DerivedCategory.Q.obj E.resolution)
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale N₀) ≅ Y₀.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale N₁) ≅ Y₁.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre d).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor)))) :
    ∀ ψ, ι.hom ≫ E.morphism = ψ →
    ∃ V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ N₁,
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨V₁.total, V₁.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk V₁.proj rfl
    let a := b + (r₀ : ℤ) - r₁
    ∃ (hV : IsSeparatedDMFiniteType V) (hf : IsFlatMorphismDMStacks π.left)
      (hd : IsPureRelativeDimensionDMStacks π.left r₁) (C : ClosedSubstack V.X),
      rationalChowFlatPullback hV hX π hf r₁ hd a
        (behrendFantechiVirtualClass hX hB p E W) =
          closedSubstackFundamentalChowClass V hV C (a + (r₁ : ℤ)) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → N₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation d ψ N₁ b₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : V₁.total.toSchPseudofunctor.CoGrothendieck),
        C.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map V₁.proj).obj y) (V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  rintro ψ rfl
  subst N₁ N₀
  obtain rfl := eq_of_heq hδ
  let P := GlobalTwoTermPresentation.of hX.1 d hneg hzero ι
  obtain ⟨C, hc, _, crit⟩ := regularSpecialization_fixedPresentation hX hB p E W P b₀ b₁ hb
  obtain ⟨hV, hf, hd, _⟩ := W.bundle_geometry hX hB p E
  exact ⟨W.V₁, hV, hf, hd, C, hc, crit⟩

end HodgeAtoms.Stack
