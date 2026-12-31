module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.stack_vector_bundle_zero_section_proper
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.is_mixed_cone_embedding.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.self_intersection_of_integral
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api

/-!
# Equivariant self-intersection in constant rank from the induced-embedding vertex identity
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The constant-rank equivariant self-intersection formula follows from the integral-class
specialization-to-zero-section identity for normal cone embeddings induced by a conormal
surjection along a smooth base change. -/
theorem conormalSurjectionPullback_push_eq_chern_of_induced_vertex
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    (hiProp : IsProperMorphismDMStacks F.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i))
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ (x : Pseudofunctor.CoGrothendieck
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor) (t : x.base),
        (N.pullback x).rank t = s)
    (hvertex : ∀ {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
      (_ : IsClosedImmersion w.left) (hW : IsSeparatedDMFiniteType W)
      (hZ : IsSeparatedDMFiniteType Z) (hwProp : IsProperMorphismDMStacks hW hZ w)
      {F₀ X₀ : StackInGroupoids.{u}} {f₀ : StackInGroupoids.Hom F₀ X₀}
      (_ : IsClosedImmersion f₀) {N₀ : StackFiniteLocallyFreeModule F₀}
      {pW : StackInGroupoids.Hom W.X F₀} {pZ : StackInGroupoids.Hom Z.X X₀}
      (cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
          (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₀) ≅
        (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
          (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
      (_ : IsTwoCartesian pW w.left f₀ pZ)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
      (q₀ : StackConormalSurjection f₀ N₀)
      (G : NormalConeEmbeddingInBundle w hW s (stackFiniteLocallyFree_pullback pW N₀))
      (_ : G.IsInducedBy pZ cell q₀) (a : ℤ)
      (hs₀ : IsProperMorphismDMStacks hW G.bundleFinite
        (vectorBundleZeroSectionOver W hW.1 (stackFiniteLocallyFree_pullback pW N₀) G.bundle))
      (T : {T : IntegralClosedSubstack W //
        T.dimension = WithBot.some (Int.toNat a : ℕ∞) ∧ 0 ≤ a}),
      chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper
          ((stackDeformationSpecialization_existsUnique G.deformation hZ G.deformationFinite
            G.parameterFlat G.openFlat G.openDim a).exists.choose
            (chowProperPushforward k a hW hZ w hwProp
              ((rationalChowQuotientComparison W hW a).exists.choose
                (Submodule.Quotient.mk (Finsupp.single T 1))))) =
        chowProperPushforward k a hW G.bundleFinite
          (vectorBundleZeroSectionOver W hW.1 (stackFiniteLocallyFree_pullback pW N₀) G.bundle) hs₀
          ((rationalChowQuotientComparison W hW a).exists.choose
            (Submodule.Quotient.mk (Finsupp.single T 1))))
    (v : ℤ) (y : EquivariantChowGroup F v) :
    inc[F, v - (s : ℤ)] (conormalSurjectionPullback i hi q s hN v
        (equivariantChowPushforward F X i hiProp v y)) =
      equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
        equivariantOperationalChowClass_mem_ring F (s : ℤ) (equivariantChowChernClass F N s)⟩
        (inc[F, v] y) := by
  by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton F v hF
    rw [Subsingleton.elim y 0, map_zero, map_zero, map_zero, map_zero]
    exact (LinearMap.map_zero _).symm
  have hX : Nonempty (GeometricPoint X.toStackOver.X) := hF.map fun p =>
    letI := p.instField
    letI := p.instIsAlgClosed
    { K := p.K
      point := p.point.vcomp (coherentActionUnderlyingMap Tgrp F.stack F.action
        X.stack X.action i).left }
  obtain ⟨c, hcX, hcF, hcs⟩ : ∃ c : ℕ, X.toStackOver.chowDimension - v < (c : ℤ) ∧
      F.toStackOver.chowDimension - v < (c : ℤ) ∧
      F.toStackOver.chowDimension - (v - (s : ℤ)) < (c : ℤ) :=
    ⟨(max (X.toStackOver.chowDimension - v) (F.toStackOver.chowDimension - (v - (s : ℤ))) + 1).toNat,
      by omega, by omega, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension,
      a.codim = c := ⟨mkStandardStablePair v _ c hcX, rfl⟩
  subst ha
  let aF : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension :=
    ⟨a.codim, hcF, a.pair, a.classifying, a.classifies⟩
  have hMF := (F.comparisons v).mixedDM aF
  have hMX := (X.comparisons v).mixedDM a
  have hp := (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies F.stack X.stack
    F.action X.action F.isDM X.isDM i).2.2.2.1 hMF hMX hiProp
  have hr : ∀ (x : (aF.mixed (stackActionQuotientForget Tgrp F.stack
        F.action)).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (aF.toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N).pullback x).rank t = s :=
    fun x t => hN ((Pseudofunctor.CoGrothendieck.map (aF.toQuotient
      (stackActionQuotientForget Tgrp F.stack F.action)).left).obj x) t
  have hdeg : v + a.pair.dimension - r - (s : ℤ) = v - (s : ℤ) + a.pair.dimension - r := by ring
  obtain ⟨G, hG⟩ := exists_isMixedConeEmbedding i hi q s hN v a hcs
  obtain ⟨cell, hInd⟩ := isMixedConeEmbedding_exists_isInducedBy hG
  have hs₀ := stackVectorBundle_zeroSection_proper
    ((shiftedStablePair s a hcs).mixed (stackActionQuotientForget Tgrp F.stack F.action))
    ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a hcs))
    (stackFiniteLocallyFree_pullback ((shiftedStablePair s a hcs).toQuotient
      (stackActionQuotientForget Tgrp F.stack F.action)).left N)
    G.bundle G.bundleFinite
  have hev : equivariantChowEval X v hX a (equivariantChowPushforward F X i hiProp v y) =
      chowProperPushforward k (v + a.pair.dimension - r) hMF hMX _ hp
        (equivariantChowEval F v hF aF y) :=
    (congrArg (fun f => equivariantChowEval X v hX a (f y))
      (equivariantChowPushforward_atAnyStablePair F X i hiProp v hF hX aF hcX)).trans
      (equivariantChowPushforwardAtStablePair_eval F X i hiProp v hF hX aF hcX hMF hMX hp y)
  have hselfG := normalConeBundleVirtualPullback_push_eq_chern_of_integral hMX hp hr G
    (v + a.pair.dimension - r) hs₀
    (hvertex _ (isClosedImmersion_mixedQuotientMap F X i hi a)
      ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a hcs)) hMX hp
      (isClosedImmersion_equivariantQuotientMap i hi) cell
      (mixedQuotientMap_isTwoCartesian F X i a)
      (a.toQuotient_isRepresentableWith_smooth (stackActionQuotientForget Tgrp X.stack X.action))
      q G hInd (v + a.pair.dimension - r) hs₀)
    (equivariantChowEval F v hF aF y)
  have hpull := (congrArg (normalConeBundleVirtualPullback G hMX (v + a.pair.dimension - r))
    hev).trans hselfG
  refine Eq.trans ?_ (equivariantOpCap_chernClass_lof F N s v hF aF hcs hMF hr hdeg y).symm
  refine congrArg (inc[F, v - (s : ℤ)]) ?_
  refine (LinearMap.congr_fun (conormalSurjectionPullback_eq_at i hi q s hN v hX hF a hcs G hG)
    _).trans ?_
  refine (movingPullbackAtMixedPair_apply F X i N s v hX hF a hcs G hdeg _).trans ?_
  exact congrArg (fun z => (equivariantChowEval F (v - (s : ℤ)) hF
    (shiftedStablePair s a hcs)).symm (rationalChowReindex
      (X := ((shiftedStablePair s a hcs).mixed
        (stackActionQuotientForget Tgrp F.stack F.action)).X) hdeg z)) hpull

end HodgeAtoms.Stack
