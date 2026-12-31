module

public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.compl_nowhere_vanishing

/-!
# Self-intersection formula from the integral-class specialization identity

Combines `normalConeBundleVirtualPullback_push_eq_gysin_of_integral` and
`zeroSection_selfIntersection_eq_topChern` (Fulton Corollary 6.3 on DM stacks).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a closed immersion `w : W ⟶ Z` with a normal cone embedding `G` in a rank-`s` bundle `E`,
if specialization of `w_* [T]` followed by `G.embed_*` equals the zero-section pushforward of `[T]`
for every integral closed substack `T` of `W` of dimension `a`, then the virtual pullback of
`w_* β` equals `c_s(E) ∩ β` for every rational Chow class `β` of degree `a` on `W`. -/
theorem normalConeBundleVirtualPullback_push_eq_chern_of_integral {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    {hW : IsSeparatedDMFiniteType W} (hZ : IsSeparatedDMFiniteType Z)
    (hwProp : IsProperMorphismDMStacks hW hZ w)
    {s : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (hE : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = s)
    (G : NormalConeEmbeddingInBundle w hW s E) (a : ℤ)
    (hs₀ : IsProperMorphismDMStacks hW G.bundleFinite
      (vectorBundleZeroSectionOver W hW.1 E G.bundle))
    (hint : ∀ T : {T : IntegralClosedSubstack W //
        T.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a},
      chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper
          ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
            G.parameterFlat G.openFlat G.openDim a).exists.choose
            (chowProperPushforward K a hW hZ w hwProp
              ((rationalChowQuotientComparison W hW a).exists.choose
                (Submodule.Quotient.mk (Finsupp.single T 1))))) =
        chowProperPushforward K a hW G.bundleFinite
          (vectorBundleZeroSectionOver W hW.1 E G.bundle) hs₀
          ((rationalChowQuotientComparison W hW a).exists.choose
            (Submodule.Quotient.mk (Finsupp.single T 1))))
    (β : rationalChowGroup W.X a) :
    normalConeBundleVirtualPullback G hZ a (chowProperPushforward K a hW hZ w hwProp β) =
      chernOperationsDMStacks W hW E s hE s a β :=
  (normalConeBundleVirtualPullback_push_eq_gysin_of_integral hZ hwProp G a hs₀ hint β).trans
    (zeroSection_selfIntersection_eq_topChern W hW s E G.bundle G.bundleFinite G.bundleFlat
      G.bundleDim hs₀ a β)

end HodgeAtoms.Stack
