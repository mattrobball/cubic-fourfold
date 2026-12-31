module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_top_chern_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorInternalHom
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.DerivedPushforwardShiftedSumSections
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.coordinate_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.twisting_trivial_on_chart.flat_pullback_twist
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.twisting_trivial_on_chart.line_trivial

/-!
# Triviality of `𝒪(1)` on the standard affine chart `V ↪ P_X(E ⊕ 𝒪_X)`

On the standard affine chart `U = projectiveCompletionAffineChart ⊆ P = P_X(E ⊕ 𝒪_X)`, the
coordinate morphism `a = projectiveCompletionCoordA : L ⟶ q^* 𝒪_X` is an isomorphism by
definition of `U`. Pulling back along `j = graphMap ≫ incl : V ↪ P` trivializes `j^* 𝒪(1)`,
so `c_1(j^* 𝒪(1)) = 0` and `c_r(j^*(q^* E ⊗ 𝒪(1))) = c_r(π^* E)`. This discharges the
`hTwistingTrivOnV` hypothesis of `zeroSection_selfIntersection_eq_topChern_of_tautologicalSection`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory BigOperators

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Discharges the `hTwistingTrivOnV` hypothesis of
`zeroSection_selfIntersection_eq_topChern_of_tautologicalSection`. -/
theorem projectiveCompletion_twistingTrivOnV {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (bundleTotalSpace (W := X) hX.1 bundle).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (bundleTotalSpace (W := X) hX.1 bundle) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (bundleTotalSpace (W := X) hX.1 bundle))
    (hπFlat : IsFlatMorphismDMStacks (bundleProj hX.1 bundle).left)
    (hπDim : IsPureRelativeDimensionDMStacks (bundleProj hX.1 bundle).left r) :
    let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let V := bundleTotalSpace (W := X) hX.1 bundle
    let j : StackOver.Hom V P :=
      CategoryStruct.comp
        (X := StackOver.toOver V)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
        (Z := StackOver.toOver P)
        (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
        (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
    let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
        HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
        stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
    let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
    let F := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
    have hF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r := by
      intro x t
      change ((stackFiniteLocallyFree_pullback q.left E).pullback x ⊗ taut.twisting.pullback x).rank t = r
      have hrank : ((stackFiniteLocallyFree_pullback q.left E).pullback x).rank t =
          (E.pullback ((Pseudofunctor.CoGrothendieck.map q.left).obj x)).rank t := by rfl
      rw [FiniteLocallyFreeSheaf.rank_tensor_apply, hrank,
        bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t,
        taut.twisting_rank_eq x t, mul_one]
    let hqFlat : IsFlatMorphismDMStacks q.left := stackProjectiveBundle_isFlat hX.1 _ _
    let hqRel : IsPureRelativeDimensionDMStacks q.left r :=
      stackProjectiveBundle_isPureRelativeDimension hX.1 _ (by omega) _
    ∀ (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
      (d : ℤ) (α : rationalChowGroup X.X d),
      rationalChowFlatPullback hV hP j hj 0 hj0 d
        (cast (congrArg (rationalChowGroup P.X) (add_sub_cancel_right d (r : ℤ)))
          (chernOperationsDMStacks P hP F r hF r (d + (r : ℤ))
            (rationalChowFlatPullback hP hX q hqFlat r hqRel d α))) =
      rationalChowReindex (by omega)
        (rationalChowFlatPullback hV hX (bundleProj hX.1 bundle) hπFlat r hπDim (d - (r : ℤ))
          (chernOperationsDMStacks X hX E r bundle.rank_eq r d α)) := by
  intro P q V j hP taut F hF hqFlat hqRel hj hj0 d α
  exact topChern_twist_flatPullback_of_trivial hV hP hX j q (bundleProj hX.1 bundle)
    ((Category.assoc
      (W := StackOver.toOver V)
      (X := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
      (Y := StackOver.toOver P) (Z := StackOver.toOver X)
      (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
      (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq) q).trans
      (projectiveCompletionGraphMap_over_X X hX.1 E bundle.rank_eq bundle)) r hj hj0 hqFlat hqRel hπFlat hπDim
    E taut.twisting bundle.rank_eq taut.twisting_rank_eq hF
    (projectiveCompletionTwisting_pullback_toEtale_iso_unit X hX.1 E bundle hV.1) d α

end HodgeAtoms.Stack
