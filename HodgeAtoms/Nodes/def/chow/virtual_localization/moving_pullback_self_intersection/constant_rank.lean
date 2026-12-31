module

public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chern_class_lof
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api

/-!
# The equivariant self-intersection formula in constant rank

If the virtual pullback of a class pushed forward from the centre is the top Chern cap for ordinary
stacks, the same holds for the equivariant pullback along a conormal surjection of constant rank.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The self-intersection formula for the equivariant pullback along a conormal surjection of
constant rank `s`: pulling back `i_* y` is the cap of `y` with `c_s(N)`. The hypothesis is the same
formula for ordinary stacks. -/
theorem conormalSurjectionPullback_push_eq_chern {F X : AffineEquivariantDMStack k r}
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
    (hself : ∀ {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
      (_ : IsClosedImmersion w.left) (hW : IsSeparatedDMFiniteType W)
      (hZ : IsSeparatedDMFiniteType Z) (hwProp : IsProperMorphismDMStacks hW hZ w)
      (E : StackFiniteLocallyFreeModule W.X)
      (hE : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = s)
      (G : NormalConeEmbeddingInBundle w hW s E) (a : ℤ) (β : rationalChowGroup W.X a),
      normalConeBundleVirtualPullback G hZ a (chowProperPushforward k a hW hZ w hwProp β) =
        chernOperationsDMStacks W hW E s hE s a β)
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
  -- One good pair in the stable range of `X` and of `F` in both degrees.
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
  have hev : equivariantChowEval X v hX a (equivariantChowPushforward F X i hiProp v y) =
      chowProperPushforward k (v + a.pair.dimension - r) hMF hMX _ hp
        (equivariantChowEval F v hF aF y) :=
    (congrArg (fun f => equivariantChowEval X v hX a (f y))
      (equivariantChowPushforward_atAnyStablePair F X i hiProp v hF hX aF hcX)).trans
      (equivariantChowPushforwardAtStablePair_eval F X i hiProp v hF hX aF hcX hMF hMX hp y)
  have hpull := (congrArg (normalConeBundleVirtualPullback G hMX (v + a.pair.dimension - r))
    hev).trans (hself _ (isClosedImmersion_mixedQuotientMap F X i hi aF) hMF hMX hp _ hr G
      (v + a.pair.dimension - r) (equivariantChowEval F v hF aF y))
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
