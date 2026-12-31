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
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_lift
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- The fixed-lift criterion on a two-term complex with an identified obstruction arrow. -/
theorem regularSpecialization_arrowFixedLift
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hr : E.HasRanks r₁ r₀)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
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
        (stackFiniteLocallyFree_toEtale M₀) ≅ Y₀.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ Y₁.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre d).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor)))) :
    ∀ ψ, ι.hom ≫ E.morphism = ψ →
    ∀ (rank : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M₁.pullback x).rank t = r₁)
    (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
    (frame : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation d ψ M₁ b₁ c w s)
    (hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)) 
    (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → M₁.carrier.val.obj (op W.point)) (hw : Good W n w s)
    (hY : IsSeparatedDMFiniteType
      (⟨schemeStack W.U, W.toSource.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (x : X.X.toSchPseudofunctor.CoGrothendieck) (m : M₁.carrier.val.obj (op x))
    (φ : x ⟶ W.point) (hm : conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base),
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ConePointEquationAt W w δ s (restrictPointMap x f ≫ φ)
        (M₁.carrier.val.map (restrictPointMap x f).op m) := by
  rintro ψ rfl
  let P := GlobalTwoTermPresentation.of hX.1 d hneg hzero ι
  exact regularSpecialization_fixedLift hX hB p E hr M₁ M₀ δ P b₀ b₁ hb

/-- Even for nonflat base change, the transported frame sieve forces the
point equation along a specified lift to a chart separated of finite type. -/
theorem regularSpecialization_pulledLift
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hr : E.HasRanks r₁ r₀) (cart : IsObstructionBaseChangeSquare p p' g i e)
    (A : RelativeDmCotangentPresentation p'.left)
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
    (Good : ∀ (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op c.point)), Prop)
        (frame : ∀ c n w s, Good c n w s → IsPulledConormalFrame g.left i.left e
          hX.1 hX'.1 hB.1 hB'.1 E.presentation A P E.morphism M₁ b₁ c w s)
        (hGood : ∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (W : RelativeConeEmbeddingChart p'.left) (n : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op W.point)) (hw : Good W n w s)
    (hY : IsSeparatedDMFiniteType
      (⟨schemeStack W.U, W.toSource.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (x : X'.X.toSchPseudofunctor.CoGrothendieck) (m : (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op x))
    (φ : x ⟶ W.point) (hm : conePointSieve (stackFiniteLocallyFree_pullbackMap g.left δ) Good x m ∈ Scheme.fppfTopology x.base) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ConePointEquationAt W w (stackFiniteLocallyFree_pullbackMap g.left δ) s (restrictPointMap x f ≫ φ)
        ((stackFiniteLocallyFree_pullback g.left M₁).carrier.val.map (restrictPointMap x f).op m) := by
  obtain ⟨sq, ha, hf, hs, he⟩ := cart
  obtain ⟨F, hA, compatible, ranks⟩ := E.exists_compatibleBaseChange (hX' := hX'.1) (hB' := hB'.1)
    (p' := p'.left) g.left i.left e sq ha hf hs he A
  subst A
  refine compatible.elim fun comparison hcomparison => ?_
  let G : StackInGroupoids.Hom X'.X X.X := g.left
  have hneg := HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree
    (inducedEtaleRingedToposMorphism G hX.1 hX'.1) P.neg_locallyFree
  have hzero := HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree
    (inducedEtaleRingedToposMorphism G hX.1 hX'.1) P.zero_locallyFree
  have hψ : (pullbackPresentationIso G hX.1 hX'.1 P ≪≫ comparison).hom ≫ F.morphism =
    (pullbackPresentationIso G hX.1 hX'.1 P).hom ≫
      (dmStackDerivedPullback G hX.1 hX'.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX.1 hX'.1 hB.1 hB'.1 p.left p'.left G i.left e
          E.presentation F.presentation).val := by
    have compose {C : Type 2} [Category.{1} C] {A B D Z : C} (a : A ≅ B) (b : B ≅ D)
        (f : D ⟶ Z) (c : B ⟶ Z) (h : b.hom ≫ f = c) : (a ≪≫ b).hom ≫ f = a.hom ≫ c := by
      rw [Iso.trans_hom, Category.assoc, h]
    exact compose _ _ _ _ hcomparison
  have hdual := dualTermIso_compatibility hX.1 hX'.1 G δ P.zero_locallyFree P.neg_locallyFree P.differential b₀ b₁ hb
  let d₀ := dualTermIso hX.1 hX'.1 G M₀ P.zero P.zero_locallyFree b₀
  let d₁ := dualTermIso hX.1 hX'.1 G M₁ P.neg P.neg_locallyFree b₁
  refine regularSpecialization_arrowFixedLift hX' hB' p' F (ranks r₁ r₀ hr)
    (stackFiniteLocallyFree_pullback G M₁) (stackFiniteLocallyFree_pullback G M₀)
    (stackFiniteLocallyFree_pullbackMap G δ)
    (Y₁ := (Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing X'.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism G hX.1 hX'.1)).obj P.neg)
    (Y₀ := (Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing X'.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism G hX.1 hX'.1)).obj P.zero)
    ((Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing X'.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism G hX.1 hX'.1)).map P.differential)
    hneg hzero (pullbackPresentationIso G hX.1 hX'.1 P ≪≫ comparison) d₀ d₁ hdual _ hψ

    (stackFiniteLocallyFree_pullback_rank G M₁ r₁ rank) Good ?_ hGood W n w s hw hY x m φ hm
  intro c n w s hs
  exact (isPulledConormalFrame_iff g.left i.left e hX.1 hX'.1 hB.1 hB'.1
    E.presentation F.presentation P E.morphism M₁ b₁ c w s).mp (frame c n w s hs)

end HodgeAtoms.Stack
