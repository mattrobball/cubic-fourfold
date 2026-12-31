module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.chow_splitting
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.open_restriction.mixed_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.open_restriction.one_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.open_restriction.stage
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.shiftedStablePair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_complement_pullback.fully_faithful_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.is_mixed_cone_embedding.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.comparison_is_fibrewise_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- In a 2-Cartesian square of closed immersions every invertible cell gives an equivalence to the
2-fibre product. -/
theorem isEquivalence_lift_of_isClosedImmersion {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) (hl : IsClosedImmersion left)
    (hr : IsClosedImmersion right)
    (cell : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom))
    (b : Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell).app
      ⟨b⟩).toFunctor.IsEquivalence :=
  isEquivalence_lift_app_of_snd _ _ _ _ _ ⟨b⟩
    (isClosedImmersion_fibrewise_fullyFaithful left hl b.unop).2
    (isClosedImmersion_fibrewise_fullyFaithful left hl b.unop).1
    (isClosedImmersion_fibrewise_fullyFaithful right hr b.unop).2
    (isClosedImmersion_fibrewise_fullyFaithful right hr b.unop).1
    (fun x y ⟨e⟩ => (hsq.exists_obj_of_iso (W := b.unop) x y e).imp fun _ h => h.2)

/-- The comparison at one good pair in the stable range of all four stacks, for any locus `L` of
rank `s`. -/
theorem conormalSurjectionPullback_openRestriction_atPair {F X Z : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (j : Z.action.action ⟶ F.action.action)
    (hjc : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action F.stack F.action j).left)
    (s : ℕ)
    (hs : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback
      (equivariantQuotientMap Z F j) N).pullback x).rank t = s)
    (q' : StackConormalSurjection (equivariantQuotientMap Z X (j ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F j) N))
    (hq' : q'.IsRestriction (equivariantQuotientMap Z F j) q)
    (L : EquivariantRankLocus F N s)
    (qL : StackConormalSurjection (equivariantQuotientMap L.locus X (L.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N))
    (hqL : qL.IsRestriction (equivariantQuotientMap L.locus F L.inclusion) q)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (hL : Nonempty (GeometricPoint L.locus.toStackOver.X))
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (v : ℤ) (x : EquivariantChowGroup X v)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (haF : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (haL : L.locus.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (haZ : Z.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (hm : representableOpenImmersion _ _ (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action
      a.classifying F.stack F.action j).left) :
    openChowRestriction ((Z.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a haZ))
        ((F.comparisons (v - (s : ℤ))).mixedDM (shiftedStablePair s a haF))
        (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying F.stack F.action j) hm _
        ((equivariantChowPushforward L.locus F L.inclusion L.proper (v - (s : ℤ))
          (conormalSurjectionPullback (L.inclusion ≫ i)
            (isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi)
            qL s L.rank_eq v x)).val (shiftedStablePair s a haF)) =
      (conormalSurjectionPullback (j ≫ i)
        (isClosedImmersion_coherentActionUnderlyingMap_comp j i hjc hi) q' s hs v x).val
          (shiftedStablePair s a haZ) := by
  let aL := shiftedStablePair s a haL
  let aF := shiftedStablePair s a haF
  let aZ := shiftedStablePair s a haZ
  have hiL := isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi
  have hiZ := isClosedImmersion_coherentActionUnderlyingMap_comp j i hjc hi
  obtain ⟨G₁, hG₁⟩ := exists_isMixedConeEmbedding (L.inclusion ≫ i) hiL qL s L.rank_eq v a haL
  obtain ⟨G₀, hG₀⟩ := exists_isMixedConeEmbedding (j ≫ i) hiZ q' s hs v a haZ
  obtain ⟨cell₁, hG₁'⟩ := isMixedConeEmbedding_exists_isInducedBy hG₁
  obtain ⟨cell₀, hG₀'⟩ := isMixedConeEmbedding_exists_isInducedBy hG₀
  have hMX := (X.comparisons v).mixedDM a
  have hML := (L.locus.comparisons (v - (s : ℤ))).mixedDM aL
  have hMF := (F.comparisons (v - (s : ℤ))).mixedDM aF
  have hMZ := (Z.comparisons (v - (s : ℤ))).mixedDM aZ
  obtain ⟨j', hj', ⟨c⟩, hsq⟩ := exists_mixed_lift_rankLocus L j hs a hm
  have hmL := isProperMorphismDMStacks_stackActionMixedQuotientMapAlong Tgrp L.locus.stack
    L.locus.action a.classifying F.stack F.action L.inclusion L.locus.isDM F.isDM hML hMF L.proper
  obtain ⟨cL⟩ := mixedQuotientMapComposition L.locus F X L.inclusion i (L.inclusion ≫ i)
    (Iso.refl _) a.classifying
  obtain ⟨cZ⟩ := mixedQuotientMapComposition Z F X j i (j ≫ i) (Iso.refl _) a.classifying
  have hdeg : v + a.pair.dimension - (r : ℤ) - (s : ℤ) =
      v - (s : ℤ) + a.pair.dimension - (r : ℤ) := by ring
  have hvalL : (conormalSurjectionPullback (L.inclusion ≫ i) hiL qL s L.rank_eq v x).val aL =
      rationalChowReindex hdeg (normalConeBundleVirtualPullback G₁ hMX
        (v + a.pair.dimension - r) (equivariantChowEval X v hX a x)) := by
    rw [← equivariantChowEval_apply L.locus (v - (s : ℤ)) hL aL,
      conormalSurjectionPullback_eq_at (L.inclusion ≫ i) hiL qL s L.rank_eq v hX hL a haL G₁ hG₁]
    exact movingPullbackAtMixedPair_eval_apply (L.inclusion ≫ i) _ s v hX hL a haL G₁ x
  have hvalZ : (conormalSurjectionPullback (j ≫ i) hiZ q' s hs v x).val aZ =
      rationalChowReindex hdeg (normalConeBundleVirtualPullback G₀ hMX
        (v + a.pair.dimension - r) (equivariantChowEval X v hX a x)) := by
    rw [← equivariantChowEval_apply Z (v - (s : ℤ)) hZ aZ,
      conormalSurjectionPullback_eq_at (j ≫ i) hiZ q' s hs v hX hZ a haZ G₀ hG₀]
    exact movingPullbackAtMixedPair_eval_apply (j ≫ i) _ s v hX hZ a haZ G₀ x
  have hpush : ∀ y : EquivariantChowGroup L.locus (v - (s : ℤ)),
      (equivariantChowPushforward L.locus F L.inclusion L.proper (v - (s : ℤ)) y).val aF =
        chowProperPushforward k _ hML hMF _ hmL (y.val aL) := by
    intro y
    have h := equivariantChowPushforwardAtStablePair_eval L.locus F L.inclusion L.proper
      (v - (s : ℤ)) hL hF aL haF hML hMF hmL y
    rw [← equivariantChowPushforward_atAnyStablePair L.locus F L.inclusion L.proper (v - (s : ℤ))
      hL hF aL haF, equivariantChowEval_apply, equivariantChowEval_apply] at h
    exact h
  have hstage := openChowRestriction_normalConeBundleVirtualPullback (hW₀ := hMZ) (hW₁ := hML) hMX
    (isClosedImmersion_mixedQuotientMap L.locus X (L.inclusion ≫ i) hiL a) hj'
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j'.left cL.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) j'.left _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c _ ≪≫ cZ)
    (isClosedImmersion_equivariantQuotientMap (L.inclusion ≫ i) hiL)
    (isClosedImmersion_equivariantQuotientMap (j ≫ i) hiZ) L.rank_eq hs q qL q' hqL hq'
    cell₁ (isEquivalence_lift_of_isClosedImmersion (mixedQuotientMap_isTwoCartesian L.locus X (L.inclusion ≫ i) a)
      (isClosedImmersion_mixedQuotientMap L.locus X (L.inclusion ≫ i) hiL a)
      (isClosedImmersion_equivariantQuotientMap (L.inclusion ≫ i) hiL) cell₁)
    cell₀ (isEquivalence_lift_of_isClosedImmersion (mixedQuotientMap_isTwoCartesian Z X (j ≫ i) a)
      (isClosedImmersion_mixedQuotientMap Z X (j ≫ i) hiZ a)
      (isClosedImmersion_equivariantQuotientMap (j ≫ i) hiZ) cell₀)
    (a.toQuotient_isRepresentableWith_smooth (stackActionQuotientForget Tgrp X.stack X.action))
    G₁ hG₁' G₀ hG₀' (v + a.pair.dimension - r) (equivariantChowEval X v hX a x)
  rw [hpush, hvalL, hvalZ]
  refine (openChowRestriction_push hMF hMZ hML hMZ _ _ _ j' hm hj' hmL
    (dmStackProperIdentity _ hMZ) hsq _ _).trans ?_
  refine (LinearMap.congr_fun (chowProperPushforward_id k _ hMZ).2 _).trans ?_
  exact (openChowRestriction_reindex hMZ hML j' hj' hdeg _).trans
    (congrArg (rationalChowReindex hdeg) hstage)

/-- On an open and closed piece `Z` of `F` where `N` has rank `s`, the class obtained from the
rank-`s` pullback by pushforward to `F` restricts, at every stable pair, to the pullback given by
the restricted conormal surjection of `Z`. -/
theorem conormalSurjectionRankPullback_openRestriction {F X Z : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (j : Z.action.action ⟶ F.action.action)
    (hjo : representableOpenImmersion _ _
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action F.stack F.action j).left)
    (hjc : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action F.stack F.action j).left)
    (s : ℕ)
    (hs : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback
      (equivariantQuotientMap Z F j) N).pullback x).rank t = s)
    (q' : StackConormalSurjection (equivariantQuotientMap Z X (j ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F j) N))
    (hq' : q'.IsRestriction (equivariantQuotientMap Z F j) q)
    (v : ℤ) (x : EquivariantChowGroup X v)
    (a : EdidinGrahamStablePair (K := k) r (v - (s : ℤ)) F.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    let b : EdidinGrahamStablePair (K := k) r (v - (s : ℤ)) Z.toStackOver.chowDimension :=
      ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
    let m := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
      F.stack F.action j
    ∀ hm : representableOpenImmersion _ _ m.left,
      openChowRestriction ((Z.comparisons (v - (s : ℤ))).mixedDM b)
          ((F.comparisons (v - (s : ℤ))).mixedDM a) m hm _
          ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
            (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper
            (v - (s : ℤ)) (conormalSurjectionRankPullback i hi q s v x)).val a) =
        (conormalSurjectionPullback (j ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp j i hjc hi) q' s hs v x).val b := by
  intro b m hm
  by_cases hZ : Nonempty (GeometricPoint Z.toStackOver.X)
  swap
  · have := isEmpty_mixed_of_no_points Z hZ b
    have := rationalChowGroup_subsingleton_of_isEmpty
      (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)).X
      (v - (s : ℤ) + b.pair.dimension - r)
    exact Subsingleton.elim _ _
  have hL := nonempty_rankLocus_of_rank_eq N j hs hZ
  have hF : Nonempty (GeometricPoint F.toStackOver.X) := hZ.map fun p =>
    let _ := p.instField
    let _ := p.instIsAlgClosed
    { K := p.K
      point := p.point.vcomp (coherentActionUnderlyingMap Tgrp Z.stack Z.action
        F.stack F.action j).left }
  have hX : Nonempty (GeometricPoint X.toStackOver.X) := hF.map fun p =>
    let _ := p.instField
    let _ := p.instIsAlgClosed
    { K := p.K
      point := p.point.vcomp (coherentActionUnderlyingMap Tgrp F.stack F.action
        X.stack X.action i).left }
  obtain ⟨a₀, h₀⟩ := exists_stablePair_codim_gt (k := k) (r := r) v X.toStackOver.chowDimension
    (max (F.toStackOver.chowDimension - (v - (s : ℤ)))
      (max ((equivariantRankLocus F N s).locus.toStackOver.chowDimension - (v - (s : ℤ)))
        (Z.toStackOver.chowDimension - (v - (s : ℤ)))))
  have h₀F : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a₀.codim : ℤ) := by omega
  have h₀L : (equivariantRankLocus F N s).locus.toStackOver.chowDimension - (v - (s : ℤ)) <
      (a₀.codim : ℤ) := by omega
  have h₀Z : Z.toStackOver.chowDimension - (v - (s : ℤ)) < (a₀.codim : ℤ) := by omega
  have hm₀ : representableOpenImmersion _ _ (stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action
      a₀.classifying F.stack F.action j).left :=
    representableOpenImmersion_of_twoCartesian
      (isTwoCartesian_swap (mixedQuotientMap_isTwoCartesian Z F j a₀))
      (representableOpenImmersion_equivariantQuotientMap j hjo)
  refine openRestriction_val_eq_of_one_pair j hjo hF hZ (v - (s : ℤ)) _ _
    (shiftedStablePair s a₀ h₀F) h₀Z hm₀ ?_ a ha hm
  rw [conormalSurjectionRankPullback_eq]
  exact conormalSurjectionPullback_openRestriction_atPair i hi q j hjc s hs q' hq' (equivariantRankLocus F N s) _
    ((equivariantRankLocus F N s).restriction_isRestriction hi q) hX hF hL hZ v x a₀ h₀F h₀L h₀Z hm₀

end HodgeAtoms.Stack
