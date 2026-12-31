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

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.identified_terms

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_independent

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_independent

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_theory
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.twoFibreProductLift_id_representability
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- For a chart separated of finite type over the field, a covering cone sieve
forces the local equation with the given lift to that very chart. -/
theorem regularSpecialization_fixedLift
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hr : E.HasRanks r₁ r₀)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (rank : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M₁.pullback x).rank t = r₁)
    (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
    (frame : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ c w s)
    (hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)) 
    (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → M₁.carrier.val.obj (op W.point)) (hw : Good W n w s)
    (hY : IsSeparatedDMFiniteType
      (⟨schemeStack W.U, W.toSource.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (m : M₁.carrier.val.obj (op x))
    (φ : x ⟶ W.point) (hm : conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ConePointEquationAt W w δ s (restrictPointMap x f ≫ φ)
        (M₁.carrier.val.map (restrictPointMap x f).op m) := by
  let Y : StackOver (Spec (CommRingCat.of K)) := ⟨schemeStack W.U, W.toSource.vcomp X.toBase⟩
  let g : StackOver.Hom Y X := Over.homMk W.toSource rfl
  let i : StackOver.Hom B B := 𝟙 B.toOver
  let q : StackOver.Hom Y B := (show Y.toOver ⟶ X.toOver from g) ≫ (show X.toOver ⟶ B.toOver from p)
  let e := (Bicategory.rightUnitor (a := Y.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor)
    (g.left.vcomp p.left)).symm
  obtain ⟨F, hrF, hc⟩ := regularSpecialization_chartTheory hX hY hB p g W.etale E hr
  have geo := RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hY hB q F hrF
  obtain ⟨V, _⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec Y.X hY.1 r₁
    (stackFiniteLocallyFree_pullback g.left M₁) (stackFiniteLocallyFree_pullback_rank g.left M₁ r₁ rank)
  obtain ⟨C, sq, ⟨ht⟩, hi, _⟩ := regularSpecialization_terminalSquare W q.left e
  have lift := (isRepresentableWith_twoFibreProductLift_id_iff (P := HoldsViaSome @Etale)
    p.left g.left q.left e).mpr W.etale
  exact regularSpecialization_terminalDescent hX hY hB hB p q g i e lift
    (identity_isRepresentableWith_flat (X := B.X)) E F geo hc M₁ M₀ δ P b₀ b₁ hb V
    Good frame hGood W n w s hw C sq ht hi x m φ hm

end HodgeAtoms.Stack
