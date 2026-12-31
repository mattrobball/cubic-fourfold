module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.rank_disjoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.virtual_pullback_disjoint
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

/-!
# Off-diagonal vanishing for the pullback to a rank locus

For `t ≠ s`, pushing an equivariant Chow class forward from the locus of rank `s` to `X` and pulling
back to the locus of rank `t` gives `0`: at a common good pair the class is supported on the mixed
space of the first locus, which does not meet the mixed space of the second.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Points of the mixed spaces of the loci of ranks `s ≠ t` have no isomorphic images in the mixed
space of `X`. -/
theorem rankLocus_mixed_disjoint {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    {s t : ℕ} (Ls : EquivariantRankLocus F N s) (Lt : EquivariantRankLocus F N t) (hts : t ≠ s)
    {C : StackOver (Spec (CommRingCat.of k))}
    (c : StackOver.Hom C (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (T : Scheme.{u}) (u : T)
    (y : (StackOver.twoFibreProduct (stackActionQuotientForget Tgrp Ls.locus.stack Ls.locus.action)
      c).X.toSchPseudofunctor.obj ⟨op T⟩)
    (z : (StackOver.twoFibreProduct (stackActionQuotientForget Tgrp Lt.locus.stack Lt.locus.action)
      c).X.toSchPseudofunctor.obj ⟨op T⟩) :
    ¬ Nonempty (((stackActionMixedQuotientMapAlong Tgrp F.stack F.action c X.stack X.action
        i).left.app ⟨op T⟩).toFunctor.obj
          (((stackActionMixedQuotientMapAlong Tgrp Ls.locus.stack Ls.locus.action c F.stack F.action
            Ls.inclusion).left.app ⟨op T⟩).toFunctor.obj y) ≅
      ((stackActionMixedQuotientMapAlong Tgrp Lt.locus.stack Lt.locus.action c X.stack X.action
        (Lt.inclusion ≫ i)).left.app ⟨op T⟩).toFunctor.obj z) := fun e => by
  obtain ⟨φ⟩ := nonempty_hom_of_mixed_cells _ _ _ _ _ _ _
    (equivariantQuotientMap Ls.locus F Ls.inclusion) (equivariantQuotientMap F X i)
    (equivariantQuotientMap Lt.locus F Lt.inclusion)
    (equivariantQuotientMap Lt.locus X (Lt.inclusion ≫ i))
    (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp Ls.locus.stack Ls.locus.action c F.stack
      F.action Ls.inclusion).twoCell
    (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp F.stack F.action c X.stack X.action
      i).twoCell
    (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp Lt.locus.stack Lt.locus.action c X.stack
      X.action (Lt.inclusion ≫ i)).twoCell
    (stackActionQuotientMap_comp Tgrp Lt.locus.stack F.stack X.stack Lt.locus.action F.action
      X.action Lt.inclusion i) T
    (isClosedImmersion_fibrewise_fullyFaithful (equivariantQuotientMap F X i)
      (isClosedImmersion_equivariantQuotientMap i hi) T).2 y z e
  exact hts (rank_eq_of_hom_of_images N _ _ Ls.rank_eq Lt.rank_eq T u _ _ φ).symm

/-- Off-diagonal vanishing for `conormalSurjectionRankPullback`: for `t ≠ s`, pushing a class
from the rank-`s` locus `L s` to `X` and applying the rank-`t` pullback gives `0`. -/
theorem conormalSurjectionRankPullback_push_eq_zero_of_ne
    {F X : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp
        F.stack F.action X.stack X.action i).left)
    (hiProp : IsProperMorphismDMStacks F.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp
        F.stack F.action X.stack X.action i))
    {N : StackFiniteLocallyFreeModule (stackActionQuotient
      Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    {s t : ℕ} (hts : t ≠ s) (v : ℤ)
    (y₀ : EquivariantChowGroup (equivariantRankLocus F N s).locus v) :
    conormalSurjectionRankPullback i hi q t v
      (equivariantChowPushforward F X i hiProp v
        (equivariantChowPushforward (equivariantRankLocus F N s).locus F
          (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper v y₀)) = 0 := by
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton X v hX
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)
  by_cases hLs : Nonempty (GeometricPoint (equivariantRankLocus F N s).locus.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton (equivariantRankLocus F N s).locus v hLs
    rw [Subsingleton.elim y₀ 0, map_zero, map_zero, map_zero]
  by_cases hLt : Nonempty (GeometricPoint (equivariantRankLocus F N t).locus.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton (equivariantRankLocus F N t).locus (v - (t : ℤ)) hLt
    exact Subsingleton.elim _ _
  rw [conormalSurjectionRankPullback_eq]
  generalize (equivariantRankLocus F N t).restriction hi q = q'
  revert y₀ q'
  generalize equivariantRankLocus F N s = Ls at hLs
  generalize equivariantRankLocus F N t = Lt at hLt
  intro y₀ q'
  have hF : Nonempty (GeometricPoint F.toStackOver.X) := hLs.map fun p =>
    letI := p.instField
    letI := p.instIsAlgClosed
    { K := p.K
      point := p.point.vcomp (coherentActionUnderlyingMap Tgrp Ls.locus.stack Ls.locus.action
        F.stack F.action Ls.inclusion).left }
  -- One good pair in the stable range of `X`, `F` and the two loci.
  obtain ⟨c, hcX, hcF, hcs, hct⟩ : ∃ c : ℕ, X.toStackOver.chowDimension - v < (c : ℤ) ∧
      F.toStackOver.chowDimension - v < (c : ℤ) ∧
      Ls.locus.toStackOver.chowDimension - v < (c : ℤ) ∧
      Lt.locus.toStackOver.chowDimension - (v - (t : ℤ)) < (c : ℤ) :=
    ⟨(max (max (X.toStackOver.chowDimension - v) (F.toStackOver.chowDimension - v))
      (max (Ls.locus.toStackOver.chowDimension - v)
        (Lt.locus.toStackOver.chowDimension - (v - (t : ℤ)))) + 1).toNat,
      by omega, by omega, by omega, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension,
      a.codim = c := ⟨mkStandardStablePair v _ c hcX, rfl⟩
  subst ha
  let aF : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension :=
    ⟨a.codim, hcF, a.pair, a.classifying, a.classifies⟩
  let as : EdidinGrahamStablePair (K := k) r v Ls.locus.toStackOver.chowDimension :=
    ⟨a.codim, hcs, a.pair, a.classifying, a.classifies⟩
  have hiLt := isClosedImmersion_coherentActionUnderlyingMap_comp Lt.inclusion i Lt.isClosed hi
  obtain ⟨G, hG⟩ := exists_isMixedConeEmbedding (Lt.inclusion ≫ i) hiLt q' t Lt.rank_eq v a hct
  rw [conormalSurjectionPullback_eq_at (Lt.inclusion ≫ i) hiLt q' t Lt.rank_eq v hX hLt a hct G hG]
  refine movingPullbackAtMixedPair_eq_zero Lt.locus X (Lt.inclusion ≫ i) _ t v hX hLt a hct G _ ?_
  have hMs := (Ls.locus.comparisons v).mixedDM as
  have hMF := (F.comparisons v).mixedDM aF
  have hMX := (X.comparisons v).mixedDM a
  have hp₁ := (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies Ls.locus.stack
    F.stack Ls.locus.action F.action Ls.locus.isDM F.isDM Ls.inclusion).2.2.2.1 hMs hMF Ls.proper
  have hp₂ := (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies F.stack X.stack
    F.action X.action F.isDM X.isDM i).2.2.2.1 hMF hMX hiProp
  have hev : equivariantChowEval X v hX a (equivariantChowPushforward F X i hiProp v
      (equivariantChowPushforward Ls.locus F Ls.inclusion Ls.proper v y₀)) =
      chowProperPushforward k (v + a.pair.dimension - r) hMs hMX _
        (dmStackProperComposition hMs hMF hMX _ _ hp₁ hp₂)
        (equivariantChowEval Ls.locus v hLs as y₀) := by
    rw [equivariantChowPushforward_atAnyStablePair Ls.locus F Ls.inclusion Ls.proper v hLs hF as hcF,
      equivariantChowPushforward_atAnyStablePair F X i hiProp v hF hX aF hcX]
    refine (equivariantChowPushforwardAtStablePair_eval F X i hiProp v hF hX aF hcX hMF hMX hp₂
      _).trans ?_
    refine (congrArg _ (equivariantChowPushforwardAtStablePair_eval Ls.locus F Ls.inclusion
      Ls.proper v hLs hF as hcF hMs hMF hp₁ y₀)).trans ?_
    exact (chowProperPushforward_of_comp_eq hMs hMF hMX _ _ _ _ rfl hp₁ hp₂ _ _).symm
  refine (congrArg _ hev).trans ?_
  exact normalConeBundleVirtualPullback_push_eq_zero_of_disjoint G hMX hMs _
    (closedImmersionCompositionOnStacks _ _
      (isClosedImmersion_mixedQuotientMap Ls.locus F Ls.inclusion Ls.isClosed as)
      (isClosedImmersion_mixedQuotientMap F X i hi aF)) _
    (fun pt y => rankLocus_mixed_disjoint i hi Ls Lt hts a.classifying _ default y _) _ _

end HodgeAtoms.Stack
