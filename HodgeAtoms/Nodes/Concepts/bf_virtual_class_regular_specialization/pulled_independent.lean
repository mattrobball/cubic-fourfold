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

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- One closed cone tests every covering family of frames of the pulled arrow. -/
theorem regularSpecialization_pulledTest
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (geometry' : F.ConeHypotheses hX' hB' p' r₁ r₀)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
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
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁
      (stackFiniteLocallyFree_pullback g.left M₁))
    (Q' : BehrendFantechiQuotientPart X' hX'.1 (stackFiniteLocallyFree_pullback g.left M₀)
      (stackFiniteLocallyFree_pullback g.left M₁) (stackFiniteLocallyFree_pullbackMap g.left δ) V₁')
    (hQ' : Q'.ambient.toBase = Q'.ambientProj.vcomp X'.toBase) :
    ∃ cone' : PresentationCompatibleClosedSubconeStack X' Q'.ambient.X, cone'.p = Q'.ambientProj ∧
      BfConeRealizesObstructionArrow.{0, 0} hX'.1 hB'.1 p' F cone' V₁' (Q'.bundleEq ▸ Q'.quotient).left ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsPulledConormalFrame g.left i.left e
          hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation P E.morphism M₁ b₁ c w s)
        (_ : ∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : V₁'.total.toSchPseudofunctor.CoGrothendieck),
        (cone'.subcone.inverseImage (Q'.bundleEq ▸ Q'.quotient).left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve (N₀ := stackFiniteLocallyFree_pullback g.left M₀) (N := stackFiniteLocallyFree_pullback g.left M₁) (stackFiniteLocallyFree_pullbackMap g.left δ)
            Good ((Pseudofunctor.CoGrothendieck.map V₁'.proj).obj y)
            (V₁'.universal.1 (op y)) ∈ Scheme.fppfTopology y.base := by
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
  have crit := exists_realizedCone_pointCriterion hX' hB' p' F geometry'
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
    hneg hzero (pullbackPresentationIso G hX.1 hX'.1 P ≪≫ comparison) _ hψ
  refine (crit d₀ d₁ hdual V₁' Q' hQ').elim fun cone' hc' => ?_
  have hmem' := hc'.2.2
  refine ⟨cone', hc'.1, hc'.2.1, ?_⟩
  intro Good frame cover y
  refine hmem' Good ?_ cover y
  intro c n w s hs
  exact (isPulledConormalFrame_iff g.left i.left e hX.1 hX'.1 hB.1 hB'.1
    E.presentation F.presentation P E.morphism M₁ b₁ c w s).mp (frame c n w s hs)

/-- The frame test is independent of the covering family in the pulled presentation. -/
theorem regularSpecialization_pulledIndependent
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (geometry' : F.ConeHypotheses hX' hB' p' r₁ r₀)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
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
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁
      (stackFiniteLocallyFree_pullback g.left M₁))
    (Good : ∀ (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op c.point)), Prop)
        (frame : ∀ c n w s, Good c n w s → IsPulledConormalFrame g.left i.left e
          hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation P E.morphism M₁ b₁ c w s)
        (cover : ∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (Other : ∀ (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op c.point)), Prop)
        (frame₂ : ∀ c n w s, Other c n w s → IsPulledConormalFrame g.left i.left e
          hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation P E.morphism M₁ b₁ c w s)
        (cover₂ : ∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Other c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (x : X'.X.toSchPseudofunctor.CoGrothendieck)
    (m : (stackFiniteLocallyFree_pullback g.left M₁).carrier.val.obj (op x)) :
    conePointSieve (stackFiniteLocallyFree_pullbackMap g.left δ) Good x m ∈ Scheme.fppfTopology x.base ↔
      conePointSieve (stackFiniteLocallyFree_pullbackMap g.left δ) Other x m ∈ Scheme.fppfTopology x.base := by
  obtain ⟨Q, hQ⟩ := behrendFantechiQuotientPart_exists_over X' hX'.1
    (stackFiniteLocallyFree_pullback g.left M₀) (stackFiniteLocallyFree_pullback g.left M₁)
    (stackFiniteLocallyFree_pullbackMap g.left δ) V₁'
  obtain ⟨_, _, _, crit⟩ := regularSpecialization_pulledTest hX hX' hB hB' p p' g i e E F geometry'
    compatible M₁ M₀ δ P b₀ b₁ hb V₁' Q hQ
  obtain ⟨y, σ, hs⟩ := regularSpecialization_sectionLift V₁' x m
  have : IsIso σ.hom.base := inferInstanceAs
    (IsIso ((Pseudofunctor.CoGrothendieck.forget _).map σ.hom))
  have htest := (crit Good frame cover y).symm.trans (crit Other frame₂ cover₂ y)
  rw [← hs] at htest
  refine (Scheme.fppfTopology.pullback_mem_iff_of_isIso (i := σ.hom.base)).symm.trans
    (Iff.trans ?_ (Scheme.fppfTopology.pullback_mem_iff_of_isIso (i := σ.hom.base)))
  rw [← conePointSieve_pullback (N₀ := stackFiniteLocallyFree_pullback g.left M₀) (N := stackFiniteLocallyFree_pullback g.left M₁) (δ := stackFiniteLocallyFree_pullbackMap g.left δ) (Good := Good) σ.hom m,
    ← conePointSieve_pullback (N₀ := stackFiniteLocallyFree_pullback g.left M₀) (N := stackFiniteLocallyFree_pullback g.left M₁) (δ := stackFiniteLocallyFree_pullbackMap g.left δ) (Good := Other) σ.hom m]
  exact htest

end HodgeAtoms.Stack
