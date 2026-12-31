module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chern_class_lof
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.is_mixed_cone_embedding.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.general_stage
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.split_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" Z:max => stackActionQuotientForget Tgrp (Z).stack (Z).action
/-- **The cone identity from the splittings at good pairs.** Let `i : Y ⟶ X` be an equivariant closed
immersion with a surjection `q'` from the dual of `N₀` to its conormal sheaf, and `Z` a connected
component of `X`. Let compatible obstruction theories on the mixed spaces of `Z` and `Y` be given, with
equivariant classes `z` and `y` whose values are their virtual classes.
Suppose that at every good pair the mixed space of `Y` maps to that of `Z` over `X`, and the
restriction of the theory of `Z` splits as the theory of `Y` and the moving part `N₁^∨ ⟶ N₀^∨`.
Then the pullback given by `q'` of the push-forward of `z` is the cap of `y` with the top Chern class of `N₁`. -/
theorem conormalPullback_virtualClass_eq_chernCap {Y Z X : AffineEquivariantDMStack k r}
    (i : Y.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action i).left)
    (g : Z.action.action ⟶ X.action.action) (c' : ConnectedComponents (StackPoints X.toStackOver.X))
    (hc' : IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g).left c')
    (hg : IsProperMorphismDMStacks Z.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action g))
    {N₀ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp Y.stack Y.action).X}
    (q' : StackConormalSurjection (equivariantQuotientMap Y X i) N₀)
    (N₁ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp Y.stack Y.action).X)
    (s₀ s₁ : ℕ) (hs₀ : ∀ x, ∀ t : x.base, (N₀.pullback x).rank t = s₀)
    (hs₁ : ∀ x, ∀ t : x.base, (N₁.pullback x).rank t = s₁)
    {x₁ x₀ y₁ y₀ : ℕ} {jZ jY : ℤ} (hjZ : jZ ≤ (x₀ : ℤ) - x₁) (hjY : jY ≤ (y₀ : ℤ) - y₁)
    (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces (qMap Z))
      (Z.comparisons jZ) 0 x₁ x₀) (HA : EdidinGrahamVirtualConeHypotheses A)
    (B : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces (qMap Y))
      (Y.comparisons jY) 0 y₁ y₀) (HB : EdidinGrahamVirtualConeHypotheses B)
    (splitting : SplitsAtGoodPairs i g N₀ N₁ A B)
    (z : EquivariantChowGroup Z ((x₀ : ℤ) - x₁))
    (hz : ∀ (b : EdidinGrahamStablePair (K := k) r jZ Z.toStackOver.chowDimension)
      (hb : Z.toStackOver.chowDimension - ((x₀ : ℤ) - x₁) < (b.codim : ℤ))
      (h : 0 + (b.pair.dimension : ℤ) - r + x₀ - x₁ = (x₀ : ℤ) - x₁ + b.pair.dimension - r),
      z.val ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ =
        rationalChowReindex (X := (b.mixed (qMap Z)).X) h (behrendFantechiVirtualClass
          ((Z.comparisons jZ).mixedDM b) (A.stageBase b) (A.diagram.stage b) (A.stage b)
          (HA.stage b)))
    (y : EquivariantChowGroup Y ((y₀ : ℤ) - y₁))
    (hy : ∀ (b : EdidinGrahamStablePair (K := k) r jY Y.toStackOver.chowDimension)
      (hb : Y.toStackOver.chowDimension - ((y₀ : ℤ) - y₁) < (b.codim : ℤ))
      (h : 0 + (b.pair.dimension : ℤ) - r + y₀ - y₁ = (y₀ : ℤ) - y₁ + b.pair.dimension - r),
      y.val ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩ =
        rationalChowReindex (X := (b.mixed (qMap Y)).X) h (behrendFantechiVirtualClass
          ((Y.comparisons jY).mixedDM b) (B.stageBase b) (B.diagram.stage b) (B.stage b)
          (HB.stage b))) :
    let cc := equivariantChowChernClass Y N₁ s₁
    DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Y j) ((x₀ : ℤ) - x₁ - (s₀ : ℤ))
      (conormalSurjectionPullback i hi q' s₀ hs₀ _ (equivariantChowPushforward Z X g hg _ z)) =
    equivariantOpCap Y ⟨cc.val, equivariantOperationalChowClass_mem_ring Y s₁ cc⟩
      (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Y j) ((y₀ : ℤ) - y₁) y) := by
  intro cc
  by_cases hY : Nonempty (GeometricPoint Y.toStackOver.X)
  swap
  · have h₁ := equivariantChowGroup_subsingleton Y ((y₀ : ℤ) - y₁) hY
    have h₂ := equivariantChowGroup_subsingleton Y ((x₀ : ℤ) - x₁ - (s₀ : ℤ)) hY
    rw [Subsingleton.elim y 0, map_zero]
    refine Eq.trans (congrArg _ (Subsingleton.elim _ 0)) ?_
    rw [map_zero]
    exact (LinearMap.map_zero _).symm
  have hX : Nonempty (GeometricPoint X.toStackOver.X) :=
    nonempty_geometricPoint_of_hom (coherentActionUnderlyingMap Tgrp Y.stack Y.action
      X.stack X.action i).left hY
  have hZ : Nonempty (GeometricPoint Z.toStackOver.X) := by
    by_contra h
    have h₀ := stackPoints_isEmpty_of_not_nonempty_geometricPoint Z.toStackOver.X h
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c'
    obtain ⟨t, _⟩ : x ∈ Set.range (stackPointsMap (coherentActionUnderlyingMap Tgrp Z.stack
        Z.action X.stack X.action g).left) := by
      rw [isStackConnectedComponentInclusion_range_eq hc']; exact hx
    exact h₀.false t
  -- one good pair in every range that occurs
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ : ∃ c : ℕ,
      X.toStackOver.chowDimension - ((x₀ : ℤ) - x₁) < (c : ℤ) ∧
      Z.toStackOver.chowDimension - ((x₀ : ℤ) - x₁) < (c : ℤ) ∧
      Z.toStackOver.chowDimension - jZ < (c : ℤ) ∧
      Y.toStackOver.chowDimension - ((x₀ : ℤ) - x₁ - (s₀ : ℤ)) < (c : ℤ) ∧
      Y.toStackOver.chowDimension - ((y₀ : ℤ) - y₁) < (c : ℤ) ∧
      Y.toStackOver.chowDimension - ((y₀ : ℤ) - y₁ - (s₁ : ℤ)) < (c : ℤ) ∧
      Y.toStackOver.chowDimension - jY < (c : ℤ) :=
    ⟨(max (max (max (X.toStackOver.chowDimension - ((x₀ : ℤ) - x₁))
      (Z.toStackOver.chowDimension - jZ))
      (Y.toStackOver.chowDimension - ((x₀ : ℤ) - x₁ - (s₀ : ℤ))))
      (max (Y.toStackOver.chowDimension - ((y₀ : ℤ) - y₁ - (s₁ : ℤ)))
      (Y.toStackOver.chowDimension - jY)) + 1).toNat,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : EdidinGrahamStablePair (K := k) r jZ Z.toStackOver.chowDimension,
      a.codim = c := ⟨mkStandardStablePair jZ _ c h3, rfl⟩
  subst ha
  let aX : EdidinGrahamStablePair (K := k) r ((x₀ : ℤ) - x₁) X.toStackOver.chowDimension :=
    ⟨a.codim, h1, a.pair, a.classifying, a.classifies⟩
  let aZ : EdidinGrahamStablePair (K := k) r ((x₀ : ℤ) - x₁) Z.toStackOver.chowDimension :=
    ⟨a.codim, h2, a.pair, a.classifying, a.classifies⟩
  let aY : EdidinGrahamStablePair (K := k) r ((y₀ : ℤ) - y₁) Y.toStackOver.chowDimension :=
    ⟨a.codim, h5, a.pair, a.classifying, a.classifies⟩
  let bY : EdidinGrahamStablePair (K := k) r jY Y.toStackOver.chowDimension :=
    ⟨a.codim, h7, a.pair, a.classifying, a.classifies⟩
  have hMY := (Y.comparisons jY).mixedDM bY
  have hMZ := (Z.comparisons jZ).mixedDM a
  have hMX := (X.comparisons ((x₀ : ℤ) - x₁)).mixedDM aX
  obtain ⟨hBase, w, ⟨κ⟩, e, split⟩ := (splitsAtGoodPairs_iff ..).mp splitting a h7
  -- a mixed space of `Y` without points has no classes
  by_cases hW : Nonempty (GeometricPoint (bY.mixed (qMap Y)).X)
  swap
  · have h₀ := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hW
    have h₁ : Subsingleton (EquivariantChowGroup Y ((y₀ : ℤ) - y₁)) := by
      have : Subsingleton (rationalChowGroup (aY.mixed (qMap Y)).X
          ((y₀ : ℤ) - y₁ + aY.pair.dimension - r)) :=
        rationalChowGroup_subsingleton_of_isEmpty (bY.mixed (qMap Y)).X _
      exact (equivariantChowEval Y _ hY aY).injective.subsingleton
    have h₂ : Subsingleton (EquivariantChowGroup Y ((x₀ : ℤ) - x₁ - (s₀ : ℤ))) := by
      let cY : EdidinGrahamStablePair (K := k) r ((x₀ : ℤ) - x₁ - (s₀ : ℤ))
        Y.toStackOver.chowDimension := ⟨a.codim, h4, a.pair, a.classifying, a.classifies⟩
      have : Subsingleton (rationalChowGroup (cY.mixed (qMap Y)).X
          ((x₀ : ℤ) - x₁ - (s₀ : ℤ) + cY.pair.dimension - r)) :=
        rationalChowGroup_subsingleton_of_isEmpty (bY.mixed (qMap Y)).X _
      exact (equivariantChowEval Y _ hY cY).injective.subsingleton
    rw [Subsingleton.elim y 0, map_zero]
    refine Eq.trans (congrArg _ (Subsingleton.elim _ 0)) ?_
    rw [map_zero]
    exact (LinearMap.map_zero _).symm
  have hr : ∀ (x : (bY.mixed (qMap Y)).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (bY.toQuotient (qMap Y)).left N₁).pullback x).rank t =
        s₁ :=
    fun x t => hs₁ ((Pseudofunctor.CoGrothendieck.map (bY.toQuotient (qMap Y)).left).obj x) t
  have hdeg := IsSplitObstructionRestriction.virtualRank_eq (bY.toQuotient (qMap Y)).left N₀ _
    split hW (A.stageRanks a) (B.stageRanks bY) hs₀ hr
  have hvv : (x₀ : ℤ) - x₁ - (s₀ : ℤ) = (y₀ : ℤ) - y₁ - (s₁ : ℤ) := by omega
  obtain ⟨G, hG⟩ := exists_isMixedConeEmbedding i hi q' s₀ hs₀ ((x₀ : ℤ) - x₁) aX h4
  obtain ⟨cellG, hG'⟩ := isMixedConeEmbedding_exists_isInducedBy hG
  have hp := (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies Z.stack X.stack
    Z.action X.action Z.isDM X.isDM g).2.2.2.1 hMZ hMX hg
  -- evaluation of the push-forward of `z`
  have hev : equivariantChowEval X ((x₀ : ℤ) - x₁) hX aX
        (equivariantChowPushforward Z X g hg _ z) =
      chowProperPushforward k ((x₀ : ℤ) - x₁ + a.pair.dimension - r) hMZ hMX _ hp
        (rationalChowReindex (X := (a.mixed (qMap Z)).X)
          (show 0 + (a.pair.dimension : ℤ) - r + x₀ - x₁ =
            (x₀ : ℤ) - x₁ + a.pair.dimension - r by ring)
          (behrendFantechiVirtualClass ((Z.comparisons jZ).mixedDM a) (A.stageBase a)
            (A.diagram.stage a) (A.stage a) (HA.stage a))) := by
    refine ((congrArg (fun f => equivariantChowEval X _ hX aX (f z))
      (equivariantChowPushforward_atAnyStablePair Z X g hg _ hZ hX aZ h1)).trans
      (equivariantChowPushforwardAtStablePair_eval Z X g hg _ hZ hX aZ h1 hMZ hMX hp z)).trans ?_
    exact congrArg _ ((equivariantChowEval_apply Z _ hZ aZ z).trans (hz a h2 (by ring)))
  have hevY : equivariantChowEval Y ((y₀ : ℤ) - y₁) hY aY y =
      rationalChowReindex (X := (bY.mixed (qMap Y)).X)
        (show 0 + (a.pair.dimension : ℤ) - r + y₀ - y₁ =
          (y₀ : ℤ) - y₁ + a.pair.dimension - r by ring)
        (behrendFantechiVirtualClass ((Y.comparisons jY).mixedDM bY) (B.stageBase bY)
          (B.diagram.stage bY) (B.stage bY) (HB.stage bY)) :=
    (equivariantChowEval_apply Y _ hY aY y).trans (hy bY h5 (by ring))
  have hd₀ : (x₀ : ℤ) - x₁ + a.pair.dimension - r - (s₀ : ℤ) =
      (x₀ : ℤ) - x₁ - (s₀ : ℤ) + a.pair.dimension - r := by ring
  have hd₁ : (y₀ : ℤ) - y₁ + a.pair.dimension - r - (s₁ : ℤ) =
      (y₀ : ℤ) - y₁ - (s₁ : ℤ) + a.pair.dimension - r := by ring
  have key := virtualPullback_push_eq_chernCap_of_split hMY hMX hMZ (A.stageBase a)
    (B.stageBase bY) hBase
    (stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action a.classifying X.stack X.action i) w
    (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying X.stack X.action g)
    (representableOpenImmersion_of_twoCartesian
      (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp Z.stack Z.action a.classifying
        X.stack X.action g) (representableOpenImmersion_equivariantQuotientMap g
          (isStackConnectedComponentInclusion_open hc')))
    (isClosedImmersion_mixedQuotientMap Z X g
      (isStackConnectedComponentInclusion_isClosedImmersion hc') a) hp κ (A.diagram.stage a)
    (B.diagram.stage bY) e (A.stage a) (HA.stage a) (B.stage bY) (HB.stage bY) q' hs₀
    (bY.toQuotient (qMap Y)).left (aX.toQuotient (qMap X)).left cellG
    (mixedQuotientMap_isTwoCartesian Y X i aX)
    (aX.toQuotient_isRepresentableWith_smooth (qMap X))
    (isClosedImmersion_equivariantQuotientMap i hi) G hG' _ s₁ hr split
    (show 0 + (a.pair.dimension : ℤ) - r + x₀ - x₁ = (x₀ : ℤ) - x₁ + a.pair.dimension - r by ring)
    (show 0 + (a.pair.dimension : ℤ) - r + y₀ - y₁ = (y₀ : ℤ) - y₁ + a.pair.dimension - r by ring)
    (n := (y₀ : ℤ) - y₁ - (s₁ : ℤ) + a.pair.dimension - r) (by omega) hd₁
  refine Eq.trans ?_ (equivariantOpCap_chernClass_lof Y N₁ s₁ _ hY aY h6 hMY hr hd₁ y).symm
  refine lof_eq_lof_of_eval Y hY hvv ⟨a.codim, h4, a.pair, a.classifying, a.classifies⟩ h6 _ _ ?_
  refine ((equivariantChowEval Y _ hY _).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (congrArg (rationalChowReindex (X := (bY.mixed (qMap Y)).X) _)
    ((congrArg (equivariantChowEval Y _ hY _)
      ((LinearMap.congr_fun (conormalSurjectionPullback_eq_at i hi q' s₀ hs₀ _ hX hY aX h4 G hG)
        _).trans (movingPullbackAtMixedPair_apply Y X i N₀ s₀ _ hX hY aX h4 G hd₀ _))).trans
      ((equivariantChowEval Y _ hY _).apply_symm_apply _))).symm
  refine Eq.trans ?_ (rationalChowReindex_trans (X := (bY.mixed (qMap Y)).X) hd₀
    (show (x₀ : ℤ) - x₁ - (s₀ : ℤ) + a.pair.dimension - r =
      (y₀ : ℤ) - y₁ - (s₁ : ℤ) + a.pair.dimension - r by omega) _).symm
  refine Eq.trans ?_ (congrArg (fun t => rationalChowReindex (X := (bY.mixed (qMap Y)).X) _
    (normalConeBundleVirtualPullback G hMX _ t)) hev).symm
  refine Eq.trans ?_ key.symm
  exact congrArg (fun t => rationalChowReindex (X := (bY.mixed (qMap Y)).X) hd₁
    (chernOperationsDMStacks _ hMY _ s₁ hr s₁ _ t)) hevY

end HodgeAtoms
