module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.closed_range
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.mixed_proper
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A map on whose source a quotient bundle has constant rank pushes into
the image of that rank locus in every equivariant Chow degree. -/
theorem equivariantChowPushforward_range_rankLocus
    (X F : AffineEquivariantDMStack k r) (f : X.action.action ⟶ F.action.action)
    (hf : IsProperMorphismDMStacks X.isDM F.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action F.stack F.action f))
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (s : ℕ) (hr : ∀ x, ∀ t : x.base,
      ((stackFiniteLocallyFree_pullback (equivariantQuotientMap X F f) N).pullback x).rank t = s)
    (i : ℤ) (z : EquivariantChowGroup X i) :
    let L := equivariantRankLocus F N s
    ∃ w, equivariantChowPushforward L.locus F L.inclusion L.proper i w =
      equivariantChowPushforward X F f hf i z := by
  intro L
  by_cases hx : Nonempty (GeometricPoint X.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton X i hx
    exact ⟨0, by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  let q := equivariantQuotientMap X F f
  have hF : Nonempty (GeometricPoint F.toStackOver.X) := by
    obtain ⟨p⟩ := hx
    exact ⟨⟨p.K, p.point ≫
      (coherentActionUnderlyingMap Tgrp X.stack X.action F.stack F.action f).left⟩⟩
  have hL : Nonempty (GeometricPoint L.locus.toStackOver.X) := by
    obtain ⟨p⟩ := hx
    let T := Spec (CommRingCat.of p.K)
    let a := (stackActionQuotientAtlasMap Tgrp X.stack X.action).left
    let x := (a.app ⟨op T⟩).toFunctor.obj
      ((p.point.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    obtain ⟨t⟩ : Nonempty T := inferInstance
    have h := quotient_rank_mem_support F N ⟨T, (q.app ⟨op T⟩).toFunctor.obj x⟩ t
    have he := (rank_pullback_along_map_apply q N T x t).symm.trans (hr ⟨T, x⟩ t)
    rw [he] at h
    exact h
  obtain ⟨a, ha⟩ := exists_stablePair_codim_gt (k := k) (r := r) i X.toStackOver.chowDimension
    (max (F.toStackOver.chowDimension - i) (L.locus.toStackOver.chowDimension - i))
  have haF := lt_of_le_of_lt (le_max_left _ _) ha
  have haL := lt_of_le_of_lt (le_max_right _ _) ha
  let b : EdidinGrahamStablePair (K := k) r i L.locus.toStackOver.chowDimension :=
    ⟨a.codim, haL, a.pair, a.classifying, a.classifies⟩
  let c : EdidinGrahamStablePair (K := k) r i F.toStackOver.chowDimension :=
    ⟨a.codim, haF, a.pair, a.classifying, a.classifies⟩
  have hMX := (X.comparisons i).mixedDM a
  have hML := (L.locus.comparisons i).mixedDM b
  have hMF := (F.comparisons i).mixedDM c
  let m := stackActionMixedQuotientMapAlong Tgrp X.stack X.action a.classifying F.stack F.action f
  let n := stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
    F.stack F.action L.inclusion
  have hm := isProperMorphismDMStacks_stackActionMixedQuotientMapAlong Tgrp
    X.stack X.action a.classifying F.stack F.action f X.isDM F.isDM hMX hMF hf
  have hn := isProperMorphismDMStacks_stackActionMixedQuotientMapAlong Tgrp
    L.locus.stack L.locus.action a.classifying F.stack F.action L.inclusion
    L.locus.isDM F.isDM hML hMF L.proper
  have hl : ∀ p : StackFieldPoint
      (a.mixed (stackActionQuotientForget Tgrp X.stack X.action)).X.toSchPseudofunctor,
      ∃ y, Nonempty (((n.left.app ⟨op p.S⟩).toFunctor.obj y) ≅
        (m.left.app ⟨op p.S⟩).toFunctor.obj p.x) := by
    intro p
    apply (L.mixed_mem_iff a p.S _).mpr
    intro t
    let uX := (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left
    let uF := (a.toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left
    obtain ⟨cell, _⟩ := (mixedQuotientMap_isTwoCartesian X F f a).exists_lift_isEquivalence
    let e := TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} q uF uX m.left cell ⟨op p.S⟩ p.x
    let x := (uX.app ⟨op p.S⟩).toFunctor.obj p.x
    let y := (m.left.app ⟨op p.S⟩).toFunctor.obj p.x
    let Q := (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor
    let φ : (⟨p.S, (q.app ⟨op p.S⟩).toFunctor.obj x⟩ : Q.CoGrothendieck) ⟶
        ⟨p.S, (uF.app ⟨op p.S⟩).toFunctor.obj y⟩ :=
      ⟨𝟙 p.S, e.hom ≫ ((Q.mapId ⟨op p.S⟩).inv.toNatTrans.app _)⟩
    have h := stackFiniteLocallyFree_rank_hom N φ t
    rw [show φ.base t = t by simp [φ]] at h
    exact (rank_pullback_along_map_apply uF N p.S y t).trans
      (h.symm.trans ((rank_pullback_along_map_apply q N p.S x t).symm.trans (hr ⟨p.S, x⟩ t)))
  obtain ⟨w, hw⟩ := chowProperPushforward_range_of_closedImmersion hMX hML hMF m n hm hn
    (isClosedImmersion_mixedQuotientMap L.locus F L.inclusion L.isClosed a) hl
    (i + a.pair.dimension - r) (equivariantChowEval X i hx a z)
  obtain ⟨v, rfl⟩ := (equivariantChowEval L.locus i hL b).surjective w
  refine ⟨v, (equivariantChowEval F i hF c).injective ?_⟩
  rw [equivariantChowPushforward_atAnyStablePair L.locus F L.inclusion L.proper i hL hF b haF,
    equivariantChowPushforward_atAnyStablePair X F f hf i hx hF a haF]
  exact (equivariantChowPushforwardAtStablePair_eval L.locus F L.inclusion L.proper i hL hF b
    haF hML hMF hn v).trans (hw.trans
      (equivariantChowPushforwardAtStablePair_eval X F f hf i hx hF a haF hMX hMF hm z).symm)

end HodgeAtoms.Stack
