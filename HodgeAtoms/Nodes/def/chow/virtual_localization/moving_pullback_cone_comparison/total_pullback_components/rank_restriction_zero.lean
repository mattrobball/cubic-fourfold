module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.chow_splitting
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.open_restriction.dimension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.total_pullback_components.open_restriction.disjoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.rank_disjoint
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A class pushed forward from the locus of rank `s` restricts to zero, at every stable pair, on
an open piece `Z` of `F` where `N` has another rank `t`. -/
theorem equivariantRankLocus_push_openRestriction_eq_zero {F Z : AffineEquivariantDMStack k r}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (j : Z.action.action ⟶ F.action.action)
    {s t : ℕ} (hst : t ≠ s)
    (ht : ∀ x, ∀ p : x.base, ((stackFiniteLocallyFree_pullback
      (equivariantQuotientMap Z F j) N).pullback x).rank p = t)
    (v : ℤ) (y : EquivariantChowGroup (equivariantRankLocus F N s).locus v)
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - v < (a.codim : ℤ)) :
    let b : EdidinGrahamStablePair (K := k) r v Z.toStackOver.chowDimension :=
      ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
    let m := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
      F.stack F.action j
    ∀ hm : representableOpenImmersion _ _ m.left,
      openChowRestriction ((Z.comparisons v).mixedDM b) ((F.comparisons v).mixedDM a) m hm _
          ((equivariantChowPushforward (equivariantRankLocus F N s).locus F
            (equivariantRankLocus F N s).inclusion (equivariantRankLocus F N s).proper v y).val a) =
        0 := by
  intro b m hm
  generalize equivariantRankLocus F N s = L at y
  by_cases hL : Nonempty (GeometricPoint L.locus.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton L.locus v hL
    rw [Subsingleton.elim y 0, map_zero]
    exact map_zero _
  have hF : Nonempty (GeometricPoint F.toStackOver.X) := hL.map fun p =>
    letI := p.instField
    letI := p.instIsAlgClosed
    { K := p.K
      point := p.point.vcomp (coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action
        F.stack F.action L.inclusion).left }
  have hdim : L.locus.toStackOver.chowDimension ≤ F.toStackOver.chowDimension :=
    chowDimension_le_of_representableOpenImmersion F.isDM L.locus.isDM hL _ L.isOpen
  have hFa : F.toStackOver.chowDimension - v < (a.codim : ℤ) := a.stableRange
  let aL : EdidinGrahamStablePair (K := k) r v L.locus.toStackOver.chowDimension :=
    ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
  have hLm := (L.locus.comparisons v).mixedDM aL
  have hFm := (F.comparisons v).mixedDM a
  have hp := isProperMorphismDMStacks_stackActionMixedQuotientMapAlong Tgrp L.locus.stack
    L.locus.action a.classifying F.stack F.action L.inclusion L.locus.isDM F.isDM hLm hFm L.proper
  have hval : (equivariantChowPushforward L.locus F L.inclusion L.proper v y).val a =
      chowProperPushforward k _ hLm hFm _ hp (y.val aL) := by
    have h := equivariantChowPushforwardAtStablePair_eval L.locus F L.inclusion L.proper v hL hF aL
      hFa hLm hFm hp y
    rw [← equivariantChowPushforward_atAnyStablePair L.locus F L.inclusion L.proper v hL hF aL hFa,
      equivariantChowEval_apply, equivariantChowEval_apply] at h
    exact h
  rw [hval]
  refine openChowRestriction_push_eq_zero_of_disjoint hFm _ hLm m _ hm hp ?_ _ _
  rintro Ω _ z w ⟨e⟩
  obtain ⟨cL⟩ := nonempty_iso_of_nonempty_cell (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp
    L.locus.stack L.locus.action a.classifying F.stack F.action L.inclusion).twoCell
    (Spec (CommRingCat.of Ω)) z
  obtain ⟨cZ⟩ := nonempty_iso_of_nonempty_cell (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp
    Z.stack Z.action a.classifying F.stack F.action j).twoCell (Spec (CommRingCat.of Ω)) w
  exact hst (rank_eq_of_hom_of_images N (equivariantQuotientMap L.locus F L.inclusion)
    (equivariantQuotientMap Z F j) L.rank_eq ht _ (IsLocalRing.closedPoint Ω) _ _
    (cL.inv ≫ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (stackActionQuotientForget Tgrp F.stack F.action).left a.classifying.left).app _).toFunctor.map
        e.hom ≫ cZ.hom)).symm

end HodgeAtoms.Stack
