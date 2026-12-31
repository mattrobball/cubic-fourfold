module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.excess_cone_from_self_intersection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.compl_nowhere_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.stack_vector_bundle_zero_section_proper
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Unconditional ordinary excess intersection formula for a `BehrendFantechiConeWitness H`
and any rank-`s` finite locally free module `N` on `M`. -/
theorem ordinaryExcessConeGysin_of_behrendFantechi
    {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
    {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (N : StackFiniteLocallyFreeModule M.X) (s : ℕ)
    (hr : ∀ (x : Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor) (pt : x.base),
      (N.pullback x).rank pt = s) :
    OrdinaryExcessConeGysin H N s hr
      (chernOperationsDMStacks M hM N s hr s (b + (r₀ : ℤ) - r₁)
        (behrendFantechiVirtualClass hM hB p E H)) := by
  -- Step 1: Construct total spaces `VN` for `N` and `VS` for `H.M₁ ⊕ N`.
  have hrSum : ∀ (x : Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor) (pt : x.base),
      ((stackFiniteLocallyFree_biprod H.M₁ N).pullback x).rank pt = r₁ + s :=
    fun x pt => stackFiniteLocallyFree_biprod_rank H.M₁ N r₁ s H.V₁.rank_eq hr x pt
  obtain ⟨VN⟩ := bundleGeometry_totalSpaceExists M.X hM.1 s N hr
  obtain ⟨VS⟩ := bundleGeometry_totalSpaceExists M.X hM.1 (r₁ + s)
    (stackFiniteLocallyFree_biprod H.M₁ N) hrSum
  -- Step 2: Separated DM finite-type and flat pure-relative-dimension properties.
  let V := bundleTotalSpace (W := M) hM.1 H.V₁
  let U := bundleTotalSpace (W := M) hM.1 VN
  let W := bundleTotalSpace (W := M) hM.1 VS
  let π := bundleProj (W := M) hM.1 H.V₁
  let πU := bundleProj (W := M) hM.1 VN
  let πW := bundleProj (W := M) hM.1 VS
  let s₀ := vectorBundleZeroSectionOver M hM.1 N VN
  have hV : IsSeparatedDMFiniteType V :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase M hM r₁ H.M₁ H.V₁
  obtain ⟨hπ, dπ⟩ := bundleProjection_flatPureRelativeDimension_overBase M hM r₁ H.M₁ H.V₁
  have hU : IsSeparatedDMFiniteType U :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase M hM s N VN
  obtain ⟨hπU, dπU⟩ := bundleProjection_flatPureRelativeDimension_overBase M hM s N VN
  have hW : IsSeparatedDMFiniteType W :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase M hM (r₁ + s)
      (stackFiniteLocallyFree_biprod H.M₁ N) VS
  obtain ⟨hπW, dπW⟩ := bundleProjection_flatPureRelativeDimension_overBase M hM (r₁ + s)
    (stackFiniteLocallyFree_biprod H.M₁ N) VS
  have hs₀Proper : IsProperMorphismDMStacks hM hU s₀ :=
    stackVectorBundle_zeroSection_proper M hM N VN hU
  -- Step 3: Direct-sum bundle morphisms and both 2-Cartesian squares `W ≃ V ×_M U`, `V ≃ M ×_U W`.
  obtain ⟨pr₁, pr₂, zero, hCart, hCart₂, hComp₁, hComp₂, hZero₁, hZero₂⟩ :=
    directSumBundleGeometry M hM.1 H.M₁ N H.V₁ VN VS
  obtain ⟨hpr₂, dpr₂⟩ : IsFlatMorphismDMStacks pr₂.left ∧
      IsPureRelativeDimensionDMStacks pr₂.left r₁ := by
    obtain ⟨sq, ha, _, hs⟩ := hCart
    have transfer : ∀ (Y : SchPseudofunctor.{0}) (g : Y ⟶ U.X.toSchPseudofunctor),
        sq.apex = Y → HEq sq.snd g →
        IsFlatMorphismDMStacks g ∧ IsPureRelativeDimensionDMStacks g r₁ := by
      intro Y g hY hg
      subst Y
      cases eq_of_heq hg
      exact twoCartesianSquare_snd_flat_pure sq hπ dπ
    exact transfer _ pr₂.left ha hs
  have hZeroProp : IsProperMorphismDMStacks hV hW zero :=
    isProperMorphismDMStacks_of_isTwoCartesian hM hU hV hW hs₀Proper
      (g := pr₂) (g' := π) (p' := zero) hCart₂
  refine ordinaryExcessConeGysin_of_directSum_and_selfIntersection H N s hr VN VS
    hU hπU dπU hW hπW dπW pr₁ pr₂ hpr₂ dpr₂ zero hV hZeroProp hCart
    hComp₁ hComp₂ hZero₁ hZero₂ s₀ hs₀Proper ?_ ?_
  · intro h d α
    exact (LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
      hM hU hW hV s₀ hs₀Proper pr₂ hpr₂ r₁ dpr₂ π h d zero hZeroProp hCart₂
      (b + (r₀ : ℤ) - r₁)) α).symm
  · exact zeroSection_selfIntersection_eq_topChern M hM s N VN hU hπU dπU hs₀Proper
      (b + (r₀ : ℤ) - r₁)

end HodgeAtoms.Stack
