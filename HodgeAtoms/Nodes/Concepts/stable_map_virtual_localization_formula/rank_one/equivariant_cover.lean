module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.chow_cover
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.mixed_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import Mathlib.Algebra.DirectSum.Module

/-!
# Equivariant Chow classes supported on a finite union of invariant closed substacks

If the points of a closed invariant substack are covered by finitely many others, then every
localized equivariant Chow class pushed forward from it is a sum of classes pushed forward from
those.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a 2-Cartesian square, a point of the lower left corner whose image is also the image of a
point of the upper right corner comes from the upper left corner. -/
theorem mem_range_stackPointsMap_of_isTwoCartesian {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) (b : StackPoints B) (c : StackPoints C)
    (h : stackPointsMap right b = stackPointsMap bottom c) :
    c ∈ Set.range (stackPointsMap left) := by
  have hexact : ∀ {E : StackInGroupoids.{u}} {a b : StackFieldPoint E.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((E.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (E.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro E a b hab
    induction hab with
    | rel _ _ hrel => exact StackPoints.rel_iff.mp hrel
    | refl a => exact ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    | symm _ _ _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
      exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact StackPoints.rel_trans ih₁ ih₂
  obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep b
  obtain ⟨⟨T, hT, z⟩, rfl⟩ := StackPoints.exists_rep c
  rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk, stackPointsMap_mk,
    stackPointsMap_mk] at h
  have heqv : Relation.EqvGen StackPoints.Rel
      (⟨S, hS, (right.app (.mk (op S))).toFunctor.obj x⟩ : StackFieldPoint D.toSchPseudofunctor)
      (⟨T, hT, (bottom.app (.mk (op T))).toFunctor.obj z⟩ :
        StackFieldPoint D.toSchPseudofunctor) := by
    refine StackPoints.mk_eq_mk.mp ?_
    rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    exact h
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := hexact heqv
  let xL := (B.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
  let zL := (C.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj z
  have eW : (right.app (.mk (op L))).toFunctor.obj xL ≅
      (bottom.app (.mk (op L))).toFunctor.obj zL :=
    (Cat.Hom.toNatIso (right.naturality i.op.toLoc)).app x ≪≫ e ≪≫
      (Cat.Hom.toNatIso (bottom.naturality j.op.toLoc)).symm.app z
  let yL : (TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom).obj (.mk (op L)) :=
    Limits.CategoricalPullback.mk xL zL eW
  obtain ⟨cell, hE⟩ := hsq.exists_lift_isEquivalence
  have := hE (op L)
  let l := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell).app
    ⟨op L⟩).toFunctor
  let p := l.objPreimage yL
  have ep : (left.app ⟨op L⟩).toFunctor.obj p ≅ zL :=
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} right bottom).app ⟨op L⟩).toFunctor.mapIso
      (l.objObjPreimageIso yL)
  refine ⟨Quot.mk _ ⟨L, hL, p⟩, ?_⟩
  rw [stackPointsMap_mk]
  have hm := StackPoints.mk_eq_of_pullback_iso (X := C) hL hT hL (𝟙 L) j
    ((Cat.Hom.toNatIso (C.toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫ ep)
  rwa [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at hm

variable {k : Type u} [Field k] {r : ℕ}

local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "qMap" Z:max => stackActionQuotientForget T (Z).stack (Z).action
/-- If the equivariant maps `f c` into `M` cover the points in the image of the equivariant map `g`,
then their maps of mixed spaces cover the points in the image of the map of mixed spaces of `g`. -/
theorem mixedQuotientMap_points_cover (L M : AffineEquivariantDMStack k r)
    (g : L.action.action ⟶ M.action.action) {κ : Type*} (F : κ → AffineEquivariantDMStack k r)
    (f : ∀ c, (F c).action.action ⟶ M.action.action)
    (hcov : ∀ x, ∃ c, stackPointsMap (coherentActionUnderlyingMap T L.stack L.action
        M.stack M.action g).left x ∈ Set.range (stackPointsMap
      (coherentActionUnderlyingMap T (F c).stack (F c).action M.stack M.action (f c)).left))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (x : dmFiniteTypeProperStacks.points (a.mixed (qMap L)).X) :
    ∃ c, stackPointsMap (stackActionMixedQuotientMapAlong T L.stack L.action a.classifying
        M.stack M.action g).left x ∈ Set.range (stackPointsMap
      (stackActionMixedQuotientMapAlong T (F c).stack (F c).action a.classifying
        M.stack M.action (f c)).left) := by
  have := splitTorus_smooth (k := k) r
  obtain ⟨t, H⟩ := exists_quotient_points_map T M.stack M.action
  obtain ⟨kL, hkL, hL⟩ := H L.stack L.action L.isDM.1 g
  obtain ⟨y, hy⟩ := hkL (stackPointsMap (a.toQuotient (qMap L)).left x)
  obtain ⟨c, z, hz⟩ := hcov y
  obtain ⟨kF, -, hF⟩ := H (F c).stack (F c).action (F c).isDM.1 (f c)
  obtain ⟨cell⟩ := (mixedQuotientMap_isTwoCartesian L M g a).twoCell
  have h₁ := congrFun (stackPointsMap_comp_of_iso (a.toQuotient (qMap L)).left
    (equivariantQuotientMap L M g) _ cell) x
  have h₂ := congrFun (stackPointsMap_comp_of_iso
    (stackActionMixedQuotientMapAlong T L.stack L.action a.classifying M.stack M.action g).left
    (a.toQuotient (qMap M)).left _ (Iso.refl _)) x
  refine ⟨c, mem_range_stackPointsMap_of_isTwoCartesian
    (mixedQuotientMap_isTwoCartesian (F c) M (f c) a) (kF z) _ ?_⟩
  refine (hF z).trans ((congrArg t hz).trans ((hL y).symm.trans ?_))
  exact (congrArg (stackPointsMap (equivariantQuotientMap L M g)) hy).trans (h₁.trans h₂.symm)

/-- Equivariant Chow classes of each degree pushed forward from a closed invariant substack covered
by finitely many others are sums of classes pushed forward from those. -/
theorem equivariantChowPushforward_mem_iSup_range (L M : AffineEquivariantDMStack k r)
    (g : L.action.action ⟶ M.action.action)
    (hg : IsClosedImmersion
      (coherentActionUnderlyingMap T L.stack L.action M.stack M.action g).left)
    (hgp : IsProperMorphismDMStacks L.isDM M.isDM
      (coherentActionUnderlyingMap T L.stack L.action M.stack M.action g))
    {κ : Type*} [Finite κ] (F : κ → AffineEquivariantDMStack k r)
    (f : ∀ c, (F c).action.action ⟶ M.action.action)
    (hf : ∀ c, IsClosedImmersion
      (coherentActionUnderlyingMap T (F c).stack (F c).action M.stack M.action (f c)).left)
    (hfp : ∀ c, IsProperMorphismDMStacks (F c).isDM M.isDM
      (coherentActionUnderlyingMap T (F c).stack (F c).action M.stack M.action (f c)))
    (hcov : ∀ x, ∃ c, stackPointsMap (coherentActionUnderlyingMap T L.stack L.action
        M.stack M.action g).left x ∈ Set.range (stackPointsMap
      (coherentActionUnderlyingMap T (F c).stack (F c).action M.stack M.action (f c)).left))
    (j : ℤ) (x : EquivariantChowGroup L j) :
    equivariantChowPushforward L M g hgp j x ∈
      ⨆ c, LinearMap.range (equivariantChowPushforward (F c) M (f c) (hfp c) j) := by
  by_cases hM : Nonempty (GeometricPoint M.toStackOver.X)
  swap
  · rw [(equivariantChowGroup_subsingleton M j hM).elim (equivariantChowPushforward L M g hgp j x) 0]
    exact Submodule.zero_mem _
  by_cases hL : Nonempty (GeometricPoint L.toStackOver.X)
  swap
  · rw [(equivariantChowGroup_subsingleton L j hL).elim x 0, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨D, hD⟩ := (Set.finite_range fun c => (F c).toStackOver.chowDimension).bddAbove
  obtain ⟨a, ha⟩ := exists_stablePair_codim_gt (k := k) (r := r) j D
    (max (D - j) (max (L.toStackOver.chowDimension - j) (M.toStackOver.chowDimension - j)))
  have haL : L.toStackOver.chowDimension - j < a.codim := by omega
  have haM : M.toStackOver.chowDimension - j < a.codim := by omega
  have haF : ∀ c, (F c).toStackOver.chowDimension - j < a.codim := fun c => by
    have := hD ⟨c, rfl⟩
    dsimp only at this
    omega
  let aL : EdidinGrahamStablePair (K := k) r j L.toStackOver.chowDimension :=
    ⟨a.codim, haL, a.pair, a.classifying, a.classifies⟩
  let aM : EdidinGrahamStablePair (K := k) r j M.toStackOver.chowDimension :=
    ⟨a.codim, haM, a.pair, a.classifying, a.classifies⟩
  let aF : ∀ c, EdidinGrahamStablePair (K := k) r j (F c).toStackOver.chowDimension := fun c =>
    ⟨a.codim, haF c, a.pair, a.classifying, a.classifies⟩
  obtain ⟨hX, hY, _, hproper, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies L.stack M.stack L.action M.action L.isDM M.isDM g
  have hF := fun c => (equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies (F c).stack M.stack (F c).action M.action (F c).isDM M.isDM (f c)).1
  have hFp := fun c => (equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies (F c).stack M.stack (F c).action M.action (F c).isDM M.isDM (f c)).2.2.2.1
      (hF c) hY (hfp c)
  have hp := hproper hX hY hgp
  have key := chowProperPushforward_mem_iSup_range hX hY _
    (isClosedImmersion_mixedQuotientMap L M g hg aL) hp hF _
    (fun c => isClosedImmersion_mixedQuotientMap (F c) M (f c) (hf c) (aF c)) hFp
    (mixedQuotientMap_points_cover L M g F f hcov aL) (j + a.pair.dimension - r)
    (equivariantChowEval L j hL aL x)
  let ev := equivariantChowEval M j hM aM
  have hle : (⨆ c, LinearMap.range (chowProperPushforward k (j + a.pair.dimension - r) (hF c) hY
      (stackActionMixedQuotientMapAlong T (F c).stack (F c).action a.classifying M.stack M.action
        (f c)) (hFp c))) ≤
      (⨆ c, LinearMap.range (equivariantChowPushforward (F c) M (f c) (hfp c) j)).comap
        ev.symm.toLinearMap := by
    refine iSup_le fun c => ?_
    rintro _ ⟨y, rfl⟩
    change ev.symm _ ∈ (⨆ c, LinearMap.range
      (equivariantChowPushforward (F c) M (f c) (hfp c) j))
    by_cases hc : Nonempty (GeometricPoint (F c).toStackOver.X)
    · obtain ⟨w, rfl⟩ := (equivariantChowEval (F c) j hc (aF c)).surjective y
      refine le_iSup (fun c => LinearMap.range
        (equivariantChowPushforward (F c) M (f c) (hfp c) j)) c ⟨w, ev.injective ?_⟩
      rw [equivariantChowPushforward_atAnyStablePair (F c) M (f c) (hfp c) j hc hM (aF c) haM]
      exact (equivariantChowPushforwardAtStablePair_eval (F c) M (f c) (hfp c) j hc hM (aF c) haM
        (hF c) hY (hFp c) w).trans (ev.apply_symm_apply _).symm
    · have := isEmpty_mixed_of_no_points (F c) hc (aF c)
      have hzero := rationalChowGroup_subsingleton_of_isEmpty ((aF c).mixed (qMap (F c))).X
        (j + a.pair.dimension - r)
      let P := chowProperPushforward k (j + a.pair.dimension - r) (hF c) hY
        (stackActionMixedQuotientMapAlong T (F c).stack (F c).action a.classifying M.stack M.action
          (f c)) (hFp c)
      have e : ev.symm (P y) = 0 := (congrArg (fun y => ev.symm (P y)) (hzero.elim y 0)).trans
        ((congrArg ev.symm (LinearMap.map_zero P)).trans (LinearEquiv.map_zero ev.symm))
      exact (congrArg (fun t => t ∈ (⨆ c, LinearMap.range
        (equivariantChowPushforward (F c) M (f c) (hfp c) j))) e).mpr (Submodule.zero_mem _)
  have hx : ev.symm _ ∈ ⨆ c, LinearMap.range (equivariantChowPushforward (F c) M (f c) (hfp c) j) :=
    hle key
  convert hx using 1
  refine ev.injective ?_
  rw [equivariantChowPushforward_atAnyStablePair L M g hgp j hL hM aL haM]
  exact (equivariantChowPushforwardAtStablePair_eval L M g hgp j hL hM aL haM hX hY hp x).trans
    (ev.apply_symm_apply _).symm

/-- Localized equivariant Chow classes pushed forward from a closed invariant substack covered by
finitely many others are sums of classes pushed forward from those. -/
theorem localizedEquivariantChowPushforward_mem_iSup_range (L M : AffineEquivariantDMStack k r)
    (g : L.action.action ⟶ M.action.action)
    (hg : IsClosedImmersion
      (coherentActionUnderlyingMap T L.stack L.action M.stack M.action g).left)
    (hgp : IsProperMorphismDMStacks L.isDM M.isDM
      (coherentActionUnderlyingMap T L.stack L.action M.stack M.action g))
    {κ : Type*} [Finite κ] (F : κ → AffineEquivariantDMStack k r)
    (f : ∀ c, (F c).action.action ⟶ M.action.action)
    (hf : ∀ c, IsClosedImmersion
      (coherentActionUnderlyingMap T (F c).stack (F c).action M.stack M.action (f c)).left)
    (hfp : ∀ c, IsProperMorphismDMStacks (F c).isDM M.isDM
      (coherentActionUnderlyingMap T (F c).stack (F c).action M.stack M.action (f c)))
    (hcov : ∀ x, ∃ c, stackPointsMap (coherentActionUnderlyingMap T L.stack L.action
        M.stack M.action g).left x ∈ Set.range (stackPointsMap
      (coherentActionUnderlyingMap T (F c).stack (F c).action M.stack M.action (f c)).left))
    (z : LocalizedEquivariantChow L) :
    localizedEquivariantChowPushforward L M g hgp z ∈
      ⨆ c, LinearMap.range (localizedEquivariantChowPushforward (F c) M (f c) (hfp c)) := by
  classical
  let N := ⨆ c, LinearMap.range (localizedEquivariantChowPushforward (F c) M (f c) (hfp c))
  induction z using LocalizedEquivariantChow.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul b x =>
    induction x using DirectSum.induction_on with
    | zero =>
      have h := (congrArg (localizedEquivariantChowPushforward L M g hgp)
        (LocalizedEquivariantChow.tmul_zero L b)).trans (map_zero _)
      exact (congrArg (fun t => t ∈ N) h).mpr (Submodule.zero_mem _)
    | add x y hx hy =>
      have h := (congrArg (localizedEquivariantChowPushforward L M g hgp)
        (LocalizedEquivariantChow.tmul_add L b x y)).trans (map_add _ _ _)
      exact (congrArg (fun t => t ∈ N) h).mpr (Submodule.add_mem _ hx hy)
    | of j y =>
      have h₁ := localizedEquivariantChowPushforward_tmul L M g hgp b
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup L j) j y)
      have h₂ := equivariantChowTotalMap_lof L M id (equivariantChowPushforward L M g hgp) j y
      have key : ∀ w ∈ ⨆ c, LinearMap.range (equivariantChowPushforward (F c) M (f c) (hfp c) j),
          LocalizedEquivariantChow.tmul M b
            (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup M j) j w) ∈
          ⨆ c, LinearMap.range (localizedEquivariantChowPushforward (F c) M (f c) (hfp c)) := by
        intro w hw
        induction hw using Submodule.iSup_induction' with
        | mem c w hw =>
          obtain ⟨v, rfl⟩ := hw
          refine le_iSup (fun c => LinearMap.range
            (localizedEquivariantChowPushforward (F c) M (f c) (hfp c))) c
            ⟨LocalizedEquivariantChow.tmul (F c) b
              (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup (F c) j) j v), ?_⟩
          exact (localizedEquivariantChowPushforward_tmul (F c) M (f c) (hfp c) b _).trans
            (congrArg (LocalizedEquivariantChow.tmul M b)
              (equivariantChowTotalMap_lof (F c) M id
                (equivariantChowPushforward (F c) M (f c) (hfp c)) j v))
        | zero =>
          have h := (congrArg (LocalizedEquivariantChow.tmul M b)
            (map_zero (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup M j) j))).trans
              (LocalizedEquivariantChow.tmul_zero M b)
          exact (congrArg (fun t => t ∈ N) h).mpr (Submodule.zero_mem _)
        | add v w _ _ hv hw =>
          have h := (congrArg (LocalizedEquivariantChow.tmul M b)
            (map_add (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup M j) j) v w)).trans
              (LocalizedEquivariantChow.tmul_add M b _ _)
          exact (congrArg (fun t => t ∈ N) h).mpr (Submodule.add_mem _ hv hw)
      have hk := key _
        (equivariantChowPushforward_mem_iSup_range L M g hg hgp F f hf hfp hcov j y)
      exact (congrArg (fun t => t ∈ N)
        (h₁.trans (congrArg (LocalizedEquivariantChow.tmul M b) h₂))).mpr hk

/-- An element of the sum of the ranges of finitely many linear maps is a sum of values. -/
theorem exists_eq_sum_of_mem_iSup_range {R κ N : Type*} [Semiring R] [Fintype κ]
    [AddCommMonoid N] [Module R N] {A : κ → Type*} [∀ c, AddCommMonoid (A c)]
    [∀ c, Module R (A c)] (P : ∀ c, A c →ₗ[R] N) {w : N}
    (hw : w ∈ ⨆ c, LinearMap.range (P c)) : ∃ a : ∀ c, A c, w = ∑ c, P c (a c) := by
  classical
  induction hw using Submodule.iSup_induction' with
  | mem c w hw =>
    obtain ⟨v, rfl⟩ := hw
    refine ⟨Pi.single c v, ?_⟩
    rw [Fintype.sum_eq_single c fun c' h => by rw [Pi.single_eq_of_ne h, map_zero],
      Pi.single_eq_same]
  | zero => exact ⟨0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨a, rfl⟩ := hv
    obtain ⟨b, rfl⟩ := hw
    exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩

end HodgeAtoms.Stack
