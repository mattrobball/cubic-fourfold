module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_nowhere_vanishing_bridge
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_family
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_retraction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The twisting bundle `𝒪(1)` on the projective completion is the dual of `𝒪(-1)`. -/
private theorem projectiveCompletionTaut_twisting_eq_dual {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r) :
    (projectiveCompletionTaut X hX E hE).twisting =
      stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line :=
  (projectiveCompletionTaut X hX E hE).twisting_eq.trans
    (congrArg stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line_eq.symm)

/-- `q^*E ⊗ 𝒪(1)` written with the twisting field is `projectiveCompletionTensorDual`. -/
private theorem projectiveCompletionTensorDual_eq {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r) :
    stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E)
        (projectiveCompletionTaut X hX E hE).twisting =
      projectiveCompletionTensorDual X hX E hE := by
  rw [projectiveCompletionTaut_twisting_eq_dual]
  rfl

/-- A compatible family of big-site sections with a local retraction at every étale
chart point is nowhere vanishing, as a global section of the small étale restriction. -/
private theorem nowhereVanishing_of_family {S : Scheme.{u}} (Z : StackOver S)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (FH : StackFiniteLocallyFreeModule Z.X)
    (hlf : (stackFiniteLocallyFree_toEtale FH).IsLocallyFree)
    (σ : ∀ x : Z.X.toSchPseudofunctor.CoGrothendieck, FH.carrier.val.obj (op x))
    (hσ : IsPullbackSectionFamily FH σ)
    (hloc : IsLocalRetractionFamily FH σ) :
    ∃ ξ : (stackFiniteLocallyFree_toEtale FH).sections,
      IsNowhereVanishing ⟨Z, hZ⟩ ⟨stackFiniteLocallyFree_toEtale FH, hlf⟩ ξ :=
  isNowhereVanishing_of_globalSection_and_pullback_retraction Z hZ FH hlf σ
    ((isPullbackSectionFamily_iff FH σ).mp hσ) ((isLocalRetractionFamily_iff FH σ).mp hloc)

/-- The hyperplane section statement for `q^*E ⊗ 𝒪(-1)^∨`, assembled from the coordinate
section family, the local retractions and the étale bridge. -/
private theorem projectiveCompletionHyperplaneSection_tensorDual
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X) (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (H : ClosedSubstack (projectiveCompletionProjPair X hX E hE).1.X)
    (hH : IsDeligneMumford (H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (H.toStackOver (projectiveCompletionProjPair X hX E hE).1) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (H.toStackOver (projectiveCompletionProjPair X hX E hE).1))
    (hH_iff : ∀ (T : Scheme.{u})
      (x : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.obj
        (.mk (Opposite.op T))),
      H.objects.prop (.mk (Opposite.op T)) x ↔
        projectiveCompletionCoordAAtPoint X hX E hE ⟨T, x⟩ = 0) :
    ∃ (ξ : (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback
          (Z := (H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X)
          (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left
          (projectiveCompletionTensorDual X hX E hE))).sections)
      (hlf : (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback
          (Z := (H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X)
          (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left
          (projectiveCompletionTensorDual X hX E hE))).IsLocallyFree),
      IsNowhereVanishing ⟨H.toStackOver (projectiveCompletionProjPair X hX E hE).1, hH⟩
        ⟨stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback
            (Z := (H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X)
            (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left
            (projectiveCompletionTensorDual X hX E hE)), hlf⟩ ξ := by
  have hdual_rank : ∀ (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck)
      (t : y.base),
      ((stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line).pullback y).rank t
        = 1 := by
    intro y t
    rw [← projectiveCompletionTaut_twisting_eq_dual]
    exact (projectiveCompletionTaut X hX E hE).twisting_rank_eq y t
  have hrank := stackFiniteLocallyFree_pullback_rank
    (Z := (H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X)
    (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left
    (projectiveCompletionTensorDual X hX E hE) r
    (stackFiniteLocallyFree_tensor_rank_one
      (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E)
      (stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line) r
      (stackFiniteLocallyFree_pullback_rank (projectiveCompletionProjPair X hX E hE).2.left
        E r hE)
      hdual_rank)
  have hlf := stackFiniteLocallyFree_toEtale_isLocallyFree hH.1 _ r hrank
  obtain ⟨σ, hσ, hσ_eq⟩ := pullback_section_family_projectiveCompletion
    (Z := (H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X) X hX E hE
    (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left
  have hz : ∀ (U : Scheme.{u})
      (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
        ((H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X.toSchPseudofunctor)),
      projectiveCompletionCoordAAtPoint X hX E hE
        ((Pseudofunctor.CoGrothendieck.map
          (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left).obj
            (chartTestPoint U u)) = 0 := by
    intro U u
    apply (hH_iff U _).mp
    exact (chartTestPoint U u).fiber.property
  obtain ⟨ξ, hξ⟩ := nowhereVanishing_of_family
    (H.toStackOver (projectiveCompletionProjPair X hX E hE).1) hH
    (stackFiniteLocallyFree_pullback
      (Z := (H.toStackOver (projectiveCompletionProjPair X hX E hE).1).X)
      (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left
      (projectiveCompletionTensorDual X hX E hE))
    hlf σ hσ (pullback_section_local_retraction_family X hX E hE
      (H.inclusionOver (projectiveCompletionProjPair X hX E hE).1).left σ hσ_eq hz)
  exact ⟨ξ, hlf, hξ⟩

/-- On the hyperplane at infinity `H` in `P = P_X(E ⊕ 𝒪_X)`, the restriction of
`F = q^*E ⊗ 𝒪(1)` carries a nowhere-vanishing section on the small étale site. -/
@[blueprint "projective_completion_hyperplane_section"]
theorem projectiveCompletionHyperplaneSection
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let P : StackOver (Spec (CommRingCat.of K)) :=
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q : StackOver.Hom P X := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
    let F : StackFiniteLocallyFreeModule P.X :=
      stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
    ∀ (H : ClosedSubstack P.X)
      (hH : IsDeligneMumford (H.toStackOver P).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (H.toStackOver P) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (H.toStackOver P)),
      (∀ (T : Scheme.{u}) (x : P.X.toSchPseudofunctor.obj (.mk (Opposite.op T))),
        H.objects.prop (.mk (Opposite.op T)) x ↔
          projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0) →
      ∃ (ξ : (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F)).sections)
        (hlf : (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F)).IsLocallyFree),
        IsNowhereVanishing ⟨H.toStackOver P, hH⟩
          ⟨stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F), hlf⟩ ξ := by
  intro P q taut F H hH hH_iff
  exact projectiveCompletionHyperplaneSection_tensorDual X hX.1 r E bundle.rank_eq H hH hH_iff

end HodgeAtoms.Stack
