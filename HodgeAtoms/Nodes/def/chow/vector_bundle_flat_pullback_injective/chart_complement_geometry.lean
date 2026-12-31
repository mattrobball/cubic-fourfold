module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_open_equiv
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The closed complement of the standard affine chart in the projective completion
`P = P_X(E ⊕ 𝒪_X)` is the hyperplane `H` cut out by the last coordinate of the
tautological inclusion. Its open complement is the total space `V` over `P` (via `j`),
and the restriction of `F = q^*E ⊗ 𝒪(1)` to `H` carries a nowhere-vanishing section. -/
@[blueprint "projective_completion_chart_complement_geometry"]
theorem projectiveCompletionChartComplementGeometry
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace (W := X) hX.1 bundle
    let P : StackOver (Spec (CommRingCat.of K)) :=
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q : StackOver.Hom P X := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
        HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
        stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
    let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
    let F : StackFiniteLocallyFreeModule P.X :=
      stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
    let j : StackOver.Hom V P :=
      CategoryStruct.comp
        (X := StackOver.toOver V)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
        (Z := StackOver.toOver P)
        (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
        (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V),
      ∃ (H : ClosedSubstack P.X)
        (hH : IsDeligneMumford (H.toStackOver P).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (H.toStackOver P) ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (H.toStackOver P))
        (hU : IsDeligneMumford (H.openComplement P).1.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (H.openComplement P).1 ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (H.openComplement P).1)
        (eV : StackOver.Hom V (H.openComplement P).1),
        (∀ (T : Scheme.{u}) (x : P.X.toSchPseudofunctor.obj (.mk (Opposite.op T))),
          H.objects.prop (.mk (Opposite.op T)) x ↔
            projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, x⟩ = 0) ∧
        eV.left.IsFiberwiseEquiv ∧
        IsFlatMorphismDMStacks eV.left ∧ IsPureRelativeDimensionDMStacks eV.left 0 ∧
        IsProperMorphismDMStacks hV hU eV ∧
        eV.left ≫ (H.openComplement P).2.left = j.left ∧
        ∃ (ξ : (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F)).sections)
          (hlf : (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F)).IsLocallyFree),
          IsNowhereVanishing ⟨H.toStackOver P, hH⟩
            ⟨stackFiniteLocallyFree_toEtale
              (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F), hlf⟩ ξ := by
  intro V P q hP taut F j hV
  obtain ⟨H, hH, hHcoord⟩ := projectiveCompletionHyperplaneExists X hX r E bundle
  have hU := chowLocalizationOpenGood P H hP
  obtain ⟨eV, heVEquiv, heVcomp⟩ :=
    projectiveCompletionChartOpenEquiv X hX r E bundle H hHcoord
  obtain ⟨ξ, hlf, hξ⟩ :=
    projectiveCompletionHyperplaneSection X hX r E bundle H hH hHcoord
  obtain ⟨heVProper, heVFlat, heVDim⟩ :=
    equiv_isProper_flat_pureDimensionZero hV hU eV heVEquiv
  exact ⟨H, hH, hU, eV, hHcoord, heVEquiv, heVFlat, heVDim, heVProper, heVcomp, ξ, hlf, hξ⟩

end HodgeAtoms.Stack
