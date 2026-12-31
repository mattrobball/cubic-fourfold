module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.is_mixed_cone_embedding.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.shiftedStablePair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.nonempty_iff
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_embed_iso
import HodgeAtoms.Nodes.Concepts.moving_pullback_at_mixed_pair.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chow_proper_pushforward_iso_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

private theorem rankLocus_pushforward_virtualPullback_eq
    {K : Type u} [Field K]
    {ML ML₀ MF : StackOver (Spec (CommRingCat.of K))}
    (hML : IsSeparatedDMFiniteType ML) (hML₀ : IsSeparatedDMFiniteType ML₀)
    (hMF : IsSeparatedDMFiniteType MF)
    (mL : StackOver.Hom ML MF) (mL₀ : StackOver.Hom ML₀ MF)
    (hmL : IsProperMorphismDMStacks hML hMF mL)
    (hmL₀ : IsProperMorphismDMStacks hML₀ hMF mL₀)
    (ψ : StackOver.Hom ML₀ ML) (hψProp : IsProperMorphismDMStacks hML₀ hML ψ)
    (hψm : @Iso (ML₀.X.toSchPseudofunctor ⟶ MF.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.left.vcomp mL.left) mL₀.left)
    (d : ℤ) (y₁ : rationalChowGroup ML.X d) (y₀ : rationalChowGroup ML₀.X d)
    (hvirt : y₁ = chowProperPushforward K d hML₀ hML ψ hψProp y₀) :
    chowProperPushforward K d hML hMF mL hmL y₁ =
      chowProperPushforward K d hML₀ hMF mL₀ hmL₀ y₀ := by
  have hpush_virt := congrArg (chowProperPushforward K d hML hMF mL hmL) hvirt
  have hcomp := LinearMap.congr_fun
    (chowProperPushforward_comp K d hML₀ hML hMF ψ mL hψProp hmL).2 y₀
  have hiso := LinearMap.congr_fun
    (chowProperPushforward_iso_congr hML₀ hMF d
      (show StackOver.toOver ML₀ ⟶ StackOver.toOver MF from ψ ≫ mL)
      mL₀ (dmStackProperComposition hML₀ hML hMF ψ mL hψProp hmL) hmL₀ ⟨hψm⟩) y₀
  exact hpush_virt.trans (hcomp.symm.trans hiso)

private theorem conormalSurjectionRankPullback_wellDefined_atPair {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ) (v : ℤ)
    (L L₀ : EquivariantRankLocus F N s)
    (q' : StackConormalSurjection (equivariantQuotientMap L.locus X (L.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N))
    (hq' : q'.IsRestriction (equivariantQuotientMap L.locus F L.inclusion) q)
    (q₀' : StackConormalSurjection (equivariantQuotientMap L₀.locus X (L₀.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L₀.locus F L₀.inclusion) N))
    (hq₀' : q₀'.IsRestriction (equivariantQuotientMap L₀.locus F L₀.inclusion) q)
    (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (hL : Nonempty (GeometricPoint L.locus.toStackOver.X))
    (hL₀ : Nonempty (GeometricPoint L₀.locus.toStackOver.X))
    (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
    (haF : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (haL : L.locus.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (haL₀ : L₀.locus.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ)) :
    (equivariantChowPushforward L.locus F L.inclusion L.proper (v - (s : ℤ))).comp
        (conormalSurjectionPullback (L.inclusion ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi)
          q' s L.rank_eq v) =
      (equivariantChowPushforward L₀.locus F L₀.inclusion L₀.proper (v - (s : ℤ))).comp
        (conormalSurjectionPullback (L₀.inclusion ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp L₀.inclusion i L₀.isClosed hi)
          q₀' s L₀.rank_eq v) := by
  let bL := shiftedStablePair s a haL
  let bL₀ := shiftedStablePair s a haL₀
  let bF : EdidinGrahamStablePair (K := k) r (v - (s : ℤ)) F.toStackOver.chowDimension :=
    ⟨a.codim, haF, a.pair, a.classifying, a.classifies⟩
  have hiL := isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi
  have hiL₀ := isClosedImmersion_coherentActionUnderlyingMap_comp L₀.inclusion i L₀.isClosed hi
  obtain ⟨G₁, hG₁⟩ := exists_isMixedConeEmbedding (L.inclusion ≫ i) hiL q' s L.rank_eq v a haL
  obtain ⟨G₀, hG₀⟩ := exists_isMixedConeEmbedding (L₀.inclusion ≫ i) hiL₀ q₀' s L₀.rank_eq v a haL₀
  obtain ⟨cell₁, hG₁_ind⟩ := isMixedConeEmbedding_exists_isInducedBy hG₁
  obtain ⟨cell₀, hG₀_ind⟩ := isMixedConeEmbedding_exists_isInducedBy hG₀
  obtain ⟨φ, ψ, -, hψEquiv, -, -, -, ⟨hψm⟩, -, ⟨hψw⟩⟩ :=
    rankLocus_mixed_equiv i s v L L₀ a haF
  have hMX := (X.comparisons v).mixedDM a
  have hML := (L.locus.comparisons (v - (s : ℤ))).mixedDM bL
  have hML₀ := (L₀.locus.comparisons (v - (s : ℤ))).mixedDM bL₀
  have hMF := (F.comparisons (v - (s : ℤ))).mixedDM bF
  have hmL : IsProperMorphismDMStacks hML hMF
      (stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
        F.stack F.action L.inclusion) :=
    (equivariantChow_mixedFunctoriality bL.pair bL.classifying bL.classifies
      L.locus.stack F.stack L.locus.action F.action L.locus.isDM F.isDM
      L.inclusion).2.2.2.1 hML hMF L.proper
  have hmL₀ : IsProperMorphismDMStacks hML₀ hMF
      (stackActionMixedQuotientMapAlong Tgrp L₀.locus.stack L₀.locus.action a.classifying
        F.stack F.action L₀.inclusion) :=
    (equivariantChow_mixedFunctoriality bL₀.pair bL₀.classifying bL₀.classifies
      L₀.locus.stack F.stack L₀.locus.action F.action L₀.locus.isDM F.isDM
      L₀.inclusion).2.2.2.1 hML₀ hMF L₀.proper
  have hψProp : IsProperMorphismDMStacks hML₀ hML ψ :=
    (equiv_isProper_flat_pureDimensionZero hML₀ hML ψ hψEquiv).1
  rw [conormalSurjectionPullback_eq_at (L.inclusion ≫ i) hiL q' s L.rank_eq v hX hL a haL G₁ hG₁,
    conormalSurjectionPullback_eq_at (L₀.inclusion ≫ i) hiL₀ q₀' s L₀.rank_eq v hX hL₀ a haL₀ G₀ hG₀,
    equivariantChowPushforward_atAnyStablePair L.locus F L.inclusion L.proper (v - (s : ℤ))
      hL hF bL haF,
    equivariantChowPushforward_atAnyStablePair L₀.locus F L₀.inclusion L₀.proper (v - (s : ℤ))
      hL₀ hF bL₀ haF]
  apply LinearMap.ext
  intro x
  apply (equivariantChowEval F (v - (s : ℤ)) hF bF).injective
  change equivariantChowEval F (v - (s : ℤ)) hF bF
      (equivariantChowPushforwardAtStablePair L.locus F L.inclusion L.proper (v - (s : ℤ))
        hL hF bL haF (movingPullbackAtMixedPair L.locus X (L.inclusion ≫ i) _ s v hX hL a haL G₁ x)) =
    equivariantChowEval F (v - (s : ℤ)) hF bF
      (equivariantChowPushforwardAtStablePair L₀.locus F L₀.inclusion L₀.proper (v - (s : ℤ))
        hL₀ hF bL₀ haF (movingPullbackAtMixedPair L₀.locus X (L₀.inclusion ≫ i) _ s v hX hL₀ a haL₀ G₀ x))
  rw [equivariantChowPushforwardAtStablePair_eval L.locus F L.inclusion L.proper (v - (s : ℤ))
      hL hF bL haF hML hMF hmL,
    equivariantChowPushforwardAtStablePair_eval L₀.locus F L₀.inclusion L₀.proper (v - (s : ℤ))
      hL₀ hF bL₀ haF hML₀ hMF hmL₀,
    movingPullbackAtMixedPair_eval_apply (L.inclusion ≫ i) _ s v hX hL a haL G₁ x,
    movingPullbackAtMixedPair_eval_apply (L₀.inclusion ≫ i) _ s v hX hL₀ a haL₀ G₀ x]
  have hdeg : v + a.pair.dimension - (r : ℤ) - (s : ℤ) =
      v - (s : ℤ) + a.pair.dimension - (r : ℤ) := by ring
  refine (chowProperPushforward_reindex hML hMF _ hmL hdeg _).trans ?_
  refine Eq.trans ?_ (chowProperPushforward_reindex hML₀ hMF _ hmL₀ hdeg _).symm
  refine congrArg (rationalChowReindex hdeg) ?_
  have hvirt := rankLocus_virtualPullback_eq_of_isInducedBy hMX q q' q₀' hq' hq₀'
    cell₁ (mixedQuotientMap_isTwoCartesian L.locus X (L.inclusion ≫ i) a)
    cell₀ (mixedQuotientMap_isTwoCartesian L₀.locus X (L₀.inclusion ≫ i) a)
    (a.toQuotient_isRepresentableWith_smooth (stackActionQuotientForget Tgrp X.stack X.action))
    G₁ hG₁_ind G₀ hG₀_ind ψ hψEquiv hψProp hψw
    (v + a.pair.dimension - (r : ℤ)) (equivariantChowEval X v hX a x)
  exact rankLocus_pushforward_virtualPullback_eq hML hML₀ hMF
    (stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
      F.stack F.action L.inclusion)
    (stackActionMixedQuotientMapAlong Tgrp L₀.locus.stack L₀.locus.action a.classifying
      F.stack F.action L₀.inclusion)
    hmL hmL₀ ψ hψProp hψm (v + a.pair.dimension - (r : ℤ) - (s : ℤ)) _ _ hvirt

/-- For any two witnesses `L` and `L₀` of the rank-`s` locus of `N` and any two restrictions `q'`
and `q₀'` of `q`, the rank-locus pullback followed by proper pushforward to `F` agrees on
`A_v^T(X)`. -/
theorem conormalSurjectionRankPullback_wellDefined_proof {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ) (v : ℤ)
    (L L₀ : EquivariantRankLocus F N s)
    (q' : StackConormalSurjection (equivariantQuotientMap L.locus X (L.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N))
    (hq' : q'.IsRestriction (equivariantQuotientMap L.locus F L.inclusion) q)
    (q₀' : StackConormalSurjection (equivariantQuotientMap L₀.locus X (L₀.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L₀.locus F L₀.inclusion) N))
    (hq₀' : q₀'.IsRestriction (equivariantQuotientMap L₀.locus F L₀.inclusion) q) :
    (equivariantChowPushforward L.locus F L.inclusion L.proper (v - (s : ℤ))).comp
        (conormalSurjectionPullback (L.inclusion ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi)
          q' s L.rank_eq v) =
      (equivariantChowPushforward L₀.locus F L₀.inclusion L₀.proper (v - (s : ℤ))).comp
        (conormalSurjectionPullback (L₀.inclusion ≫ i)
          (isClosedImmersion_coherentActionUnderlyingMap_comp L₀.inclusion i L₀.isClosed hi)
          q₀' s L₀.rank_eq v) := by
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  · by_cases hL : Nonempty (GeometricPoint L.locus.toStackOver.X)
    · have hL₀ : Nonempty (GeometricPoint L₀.locus.toStackOver.X) :=
        (nonempty_equivariantRankLocus_iff L L₀).mp hL
      have hF : Nonempty (GeometricPoint F.toStackOver.X) := by
        obtain ⟨p⟩ := hL
        exact ⟨⟨p.K, p.point.vcomp
          (coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action F.stack F.action
            L.inclusion).left⟩⟩
      let bndX := X.toStackOver.chowDimension - v
      let bndF := F.toStackOver.chowDimension - (v - (s : ℤ))
      let bndL := L.locus.toStackOver.chowDimension - (v - (s : ℤ))
      let bndL₀ := L₀.locus.toStackOver.chowDimension - (v - (s : ℤ))
      let c : ℕ := (max (max bndX bndF) (max bndL bndL₀) + 1).toNat
      have hcX : bndX < (c : ℤ) := by omega
      have hcF : bndF < (c : ℤ) := by omega
      have hcL : bndL < (c : ℤ) := by omega
      have hcL₀ : bndL₀ < (c : ℤ) := by omega
      exact conormalSurjectionRankPullback_wellDefined_atPair i hi q s v L L₀ q' hq' q₀' hq₀'
        hX hL hL₀ hF (mkStandardStablePair v X.toStackOver.chowDimension c hcX) hcF hcL hcL₀
    · have hL₀ : ¬ Nonempty (GeometricPoint L₀.locus.toStackOver.X) :=
        fun h => hL ((nonempty_equivariantRankLocus_iff L L₀).mpr h)
      rw [conormalSurjectionPullback_eq_zero_of_target_empty (L.inclusion ≫ i) _ q' s L.rank_eq v hL,
        conormalSurjectionPullback_eq_zero_of_target_empty (L₀.inclusion ≫ i) _ q₀' s L₀.rank_eq v hL₀,
        LinearMap.comp_zero, LinearMap.comp_zero]
  · rw [conormalSurjectionPullback_eq_zero_of_source_empty (L.inclusion ≫ i) _ q' s L.rank_eq v hX,
      conormalSurjectionPullback_eq_zero_of_source_empty (L₀.inclusion ≫ i) _ q₀' s L₀.rank_eq v hX,
      LinearMap.comp_zero, LinearMap.comp_zero]

end HodgeAtoms.Stack
