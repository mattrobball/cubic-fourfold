module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.ordinary_excess_cone_gysin
import HodgeAtoms.Nodes.«def».chow.virtual_localization.ordinary_excess_cone_gysin.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.excess_cone_from_self_intersection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.compl_nowhere_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed_immersion
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.excess_unique_cartesian

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The Gysin image of the marked cone in the sum of its bundle with `N` does not depend on the
total spaces of the bundles and the maps between them. -/
theorem ordinaryExcessConeGysin_unique
    {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    {hM : IsSeparatedDMFiniteType M} {hB : SmoothAlgebraicStackOfDimension B b}
    {p : StackOver.Hom M B} {E : RelativePerfectObstructionTheory p.left hM.1 hB.1}
    {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (N : StackFiniteLocallyFreeModule M.X) (s : ℕ)
    (hr : ∀ (x : Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor) (pt : x.base),
      (N.pullback x).rank pt = s)
    {y y' : rationalChowGroup M.X (b + (r₀ : ℤ) - r₁ - s)}
    (hy : OrdinaryExcessConeGysin H N s hr y) (hy' : OrdinaryExcessConeGysin H N s hr y') :
    y = y' := by
  have key : ∀ {y : rationalChowGroup M.X (b + (r₀ : ℤ) - r₁ - s)},
      OrdinaryExcessConeGysin H N s hr y →
      y = chernOperationsDMStacks M hM N s hr s (b + (r₀ : ℤ) - r₁)
        (behrendFantechiVirtualClass hM hB p E H) := by
    intro y hy
    obtain ⟨hV, hπ, dπ, VN, VS, hU, hπU, dπU, hW, hπW, dπW, pr₁, pr₂, zero, proper,
      hcart, hcompW, hzero₁, hzero₂, hy_eq, hBF⟩ :=
      (ordinaryExcessConeGysin_iff H N s hr y).mp hy
    let s₀ : StackOver.Hom M (bundleTotalSpace (W := M) hM.1 VN) :=
      vectorBundleZeroSectionOver M hM.1 N VN
    have hs₀ : IsProperMorphismDMStacks hM hU s₀ :=
      isProperMorphismDMStacks_of_isClosedImmersion hM hU s₀
        (vectorBundleZeroSectionOver_isClosedImmersion M hM.1 s N VN)
    obtain ⟨hpr₂, dpr₂⟩ := isFlat_and_pure_of_isTwoCartesian_left hcart hπ dπ
    have hz : IsTwoCartesian (bundleProj (W := M) hM.1 H.V₁).left zero.left s₀.left
        pr₂.left :=
      isTwoCartesian_of_zero_components hcart (eqToIso VN.proj_zero) hzero₁ hzero₂
    have hcomp₂ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (bundleTotalSpace (W := M) hM.1 VS).X.toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor))
        (pr₂.left.vcomp (bundleProj (W := M) hM.1 VN).left)
        (bundleProj (W := M) hM.1 VS).left) :=
      ⟨(IsTwoCartesian.twoCell hcart).some.symm.trans hcompW.some⟩
    have hBase : ∀ α : rationalChowGroup M.X (b + (r₀ : ℤ) - r₁),
        chowProperPushforward k (b + (r₀ : ℤ) - r₁ + (r₁ : ℤ)) hV hW zero proper
          (rationalChowFlatPullback hV hM (bundleProj (W := M) hM.1 H.V₁) hπ r₁ dπ
            (b + (r₀ : ℤ) - r₁) α) =
        rationalChowFlatPullback hW hU pr₂ hpr₂ r₁ dpr₂ (b + (r₀ : ℤ) - r₁)
          (chowProperPushforward k (b + (r₀ : ℤ) - r₁) hM hU s₀ hs₀ α) := by
      intro α
      exact (LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
        hM hU hW hV s₀ hs₀ pr₂ hpr₂ r₁ dpr₂ (bundleProj (W := M) hM.1 H.V₁) hπ dπ zero proper hz
        (b + (r₀ : ℤ) - r₁)) α).symm
    have hSelf : ∀ α : rationalChowGroup M.X (b + (r₀ : ℤ) - r₁),
        rationalChowZeroSectionGysin M hM s N VN hU hπU dπU (b + (r₀ : ℤ) - r₁ - (s : ℤ))
          (rationalChowReindex (by omega)
            (chowProperPushforward k (b + (r₀ : ℤ) - r₁) hM hU s₀ hs₀ α)) =
        chernOperationsDMStacks M hM N s VN.rank_eq s (b + (r₀ : ℤ) - r₁) α :=
      fun α => zeroSection_selfIntersection_eq_topChern M hM s N VN hU hπU dπU hs₀ _ α
    rw [hy_eq]
    exact excessConeGysin_eq_topChern_of_selfIntersection M hM r₁ s H.M₁ N H.V₁ VN VS
      hV hπ dπ hU hπU dπU hW hπW dπW pr₂ hpr₂ dpr₂ hcomp₂ zero proper s₀ hs₀
      (b + (r₀ : ℤ) - r₁) hBase hSelf _ _ hBF
  exact (key hy).trans (key hy').symm

end HodgeAtoms
