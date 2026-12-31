module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.compl_nowhere_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.stack_vector_bundle_zero_section_proper
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_projection_flat_pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_total_space_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_zero_section_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_trivial_unit_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)

/-- On the trivial line, the zero section contributes nothing to Chow:
its self-intersection vanishes and the Gysin map is injective. -/
theorem unitLine_zeroSection_push_eq_zero
    (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
    (b : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 1 (stackFiniteLocallyFree_unit X.X))
    (hV : IsSeparatedDMFiniteType (bundleTotalSpace (W := X) hX.1 b))
    (hs : IsProperMorphismDMStacks hX hV
      (vectorBundleZeroSectionOver X hX.1 (stackFiniteLocallyFree_unit X.X) b))
    (k : ℤ) (x : rationalChowGroup X.X k) :
    chowProperPushforward ℂ k hX hV
      (vectorBundleZeroSectionOver X hX.1 (stackFiniteLocallyFree_unit X.X) b) hs x = 0 := by
  let E := stackFiniteLocallyFree_unit X.X
  let V := bundleTotalSpace (W := X) hX.1 b
  let p := bundleProj (W := X) hX.1 b
  let s := vectorBundleZeroSectionOver X hX.1 E b
  obtain ⟨hp, dp⟩ := bundleProjection_flatPureRelativeDimension X hX 1 E b
  have h := (zeroSection_selfIntersection_eq_topChern X hX 1 E b hV hp dp hs k x).trans
    ((chernVanishingTrivialUnitChern X hX b.rank_eq).2 1 k x le_rfl)
  let eq : k = k - ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) := by omega
  let z := rationalChowReindex eq (chowProperPushforward ℂ k hX hV s hs x)
  have hz : z = 0 := by
    refine (rationalChowFlatPullback_rationalChowZeroSectionGysin X hX 1 E b hV hp dp
      (k - ((1 : ℕ) : ℤ)) z).symm.trans ?_
    exact (congrArg (rationalChowFlatPullback hV hX p hp 1 dp (k - ((1 : ℕ) : ℤ))) h).trans
      (map_zero (rationalChowFlatPullback hV hX p hp 1 dp (k - ((1 : ℕ) : ℤ))))
  apply (LinearEquiv.cast (R := ℚ) (M := rationalChowGroup V.X) eq).injective
  exact hz.trans (map_zero (LinearEquiv.cast (R := ℚ) (M := rationalChowGroup V.X) eq)).symm

/-- Removing the zero section of the unit line preserves the homotopy
isomorphism on Chow groups. The closed image is specified on every test. -/
theorem unitLine_punctured_chow_bijective
    (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
    (b : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 1 (stackFiniteLocallyFree_unit X.X)) :
    let V := bundleTotalSpace (W := X) hX.1 b
    let p := bundleProj (W := X) hX.1 b
    ∃ Z : ClosedSubstack V.X,
      (∀ (T : Scheme.{0}) (z : V.X.toSchPseudofunctor.obj ⟨op T⟩),
        Z.objects.prop ⟨op T⟩ z ↔ ∃ y : X.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((b.zero.app ⟨op T⟩).toFunctor.obj y ≅ z)) ∧
      let U := (Z.openComplement V).1
      let j := (Z.openComplement V).2
      let q : StackOver.Hom U X :=
        Over.homMk (j.left ≫ p.left) (by rw [Category.assoc, Over.w p, Over.w j])
      ∃ (hU : IsSeparatedDMFiniteType U) (hq : IsFlatMorphismDMStacks q.left)
        (dq : IsPureRelativeDimensionDMStacks q.left 1),
        ∀ k : ℤ, Function.Bijective (rationalChowFlatPullback hU hX q hq 1 dq k) := by
  intro V p
  let E := stackFiniteLocallyFree_unit X.X
  let s : StackOver.Hom X V := vectorBundleZeroSectionOver X hX.1 E b
  have hs : IsClosedImmersion s.left := by
    rw [show s.left = b.zero from vectorBundleZeroSectionOver_left X hX.1 E b]
    exact bundleZeroSection_closedImmersion X hX 1 E b
  obtain ⟨Z, e, he, comp, mem⟩ := closedSubstack_of_stackClosedImmersion s hs
  refine ⟨Z, ?_, ?_⟩
  · rw [show b.zero = s.left from (vectorBundleZeroSectionOver_left X hX.1 E b).symm]
    exact mem
  intro U j q
  have hV : IsSeparatedDMFiniteType V := bundleTotalSpace_stackProperties X hX 1 E b
  have proper := stackVectorBundle_zeroSection_proper X hX E b hV
  obtain ⟨hZ, hU, hi, hj, dj, -, -⟩ := chowLocalizationSequence V Z hV
  obtain ⟨hp, dp⟩ := bundleProjection_flatPureRelativeDimension X hX 1 E b
  obtain ⟨hq, dq, hcomp⟩ := rationalChowFlatPullback_comp_zero hU hV hX j p hj hp 1 dj dp
  refine ⟨hU, hq, dq, fun k => ?_⟩
  have bij := rationalChowVectorBundleHomotopy X hX 1 E b hV hp dp k
  let m := k + ((1 : ℕ) : ℤ)
  constructor
  · intro x y hxy
    let π := rationalChowFlatPullback hV hX p hp 1 dp k
    let R := rationalChowFlatPullback hU hV j hj 0 dj m
    have hR : R (π x - π y) = 0 := by
      rw [map_sub, sub_eq_zero]
      apply (LinearEquiv.cast (R := ℚ) (M := rationalChowGroup U.X) (Int.add_zero m)).injective
      exact (hcomp k x).symm.trans (hxy.trans (hcomp k y))
    obtain ⟨z, hz⟩ := exists_chowProperPushforward_of_openComplement_eq_zero
      V Z hV hZ hU hi hj dj m _ hR
    obtain ⟨u, hu⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv hX hZ e he m).2 z
    have hw := chowProperPushforward_of_comp_eq hX hZ hV m e (Z.inclusionOver V) s comp
      (equiv_isProper_flat_pureDimensionZero hX hZ e he).1 hi proper u
    rw [hu, hz] at hw
    exact bij.1 (sub_eq_zero.mp (hw.symm.trans (unitLine_zeroSection_push_eq_zero X hX b hV proper m u)))
  · intro z
    obtain ⟨y, hy⟩ := rationalChow_openComplement_restriction_surjective V Z hV hU hj dj m z
    obtain ⟨x, rfl⟩ := bij.2 y
    exact ⟨x, (hcomp k x).trans hy⟩

end HodgeAtoms.Stack
