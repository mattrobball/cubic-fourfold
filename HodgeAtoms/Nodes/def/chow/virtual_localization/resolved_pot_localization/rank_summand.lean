module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.rank_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.split_sum
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

/-! # The rankwise Euler operator of a direct summand -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The localized Chow group of a stack without geometric points is zero. -/
theorem localizedEquivariantChow_eq_zero_of_no_point (X : AffineEquivariantDMStack k r)
    (hX : ¬ Nonempty (GeometricPoint X.toStackOver.X)) (z : LocalizedEquivariantChow X) :
    z = 0 := by
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul a x =>
    have hx : x = 0 := by
      induction x using DirectSum.induction_on with
      | zero => rfl
      | of i y =>
        have hbot : EquivariantChowGroup X i = ⊥ := by simp [EquivariantChowGroup, hX]
        have hy : y = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hbot y.val y.2)
        rw [hy]
        exact DFinsupp.single_zero i
      | add x y hx hy => rw [hx, hy]; exact add_zero 0
    rw [hx]
    exact LocalizedEquivariantChow.tmul_zero X a
  | add x y hx hy => rw [hx, hy, add_zero]

/-- If the direct sum of two bundles has constant rank, the composite of their rankwise Euler
operators is the top Chern operator of the sum. -/
theorem localizedRankwiseTopChernCap_comp_of_biprod (F : AffineEquivariantDMStack k r)
    (A B S : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (e : (stackFiniteLocallyFree_biprod A B).carrier ≅ S.carrier) (n : ℕ)
    (hS : ∀ x, ∀ t : x.base, (S.pullback x).rank t = n) (z : LocalizedEquivariantChow F) :
    localizedRankwiseTopChernCap F A (localizedRankwiseTopChernCap F B z) =
      localizedEquivariantChernCap F S n z := by
  let O := Localization (equivariantChowDenominators.{u} r)
  let L := equivariantRankLocus F A
  let push : ∀ s, LocalizedEquivariantChow (L s).locus →ₗ[O] LocalizedEquivariantChow F :=
    fun s => localizedEquivariantChowPushforward (L s).locus F (L s).inclusion (L s).proper
  suffices h : ((localizedRankwiseTopChernCap F A).comp (localizedRankwiseTopChernCap F B)).comp
      (DirectSum.toModule O ℕ (LocalizedEquivariantChow F) push) =
      (localizedEquivariantChernCap F S n).comp
        (DirectSum.toModule O ℕ (LocalizedEquivariantChow F) push) by
    obtain ⟨w, rfl⟩ := (localizedRankLocusChowDecomposition F A).2 z
    exact LinearMap.congr_fun h w
  apply DirectSum.linearMap_ext
  intro s
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
  by_cases hp : Nonempty (GeometricPoint (L s).locus.toStackOver.X)
  · let q := equivariantQuotientMap (L s).locus F (L s).inclusion
    let A' := stackFiniteLocallyFree_pullback q A
    let B' := stackFiniteLocallyFree_pullback q B
    let S' := stackFiniteLocallyFree_pullback q S
    obtain ⟨b⟩ := stackFiniteLocallyFree_pullback_biprod q A B
    let e' : (stackFiniteLocallyFree_biprod A' B').carrier ≅ S'.carrier :=
      b.symm ≪≫ stackFiniteLocallyFree_pullbackCarrierIso q e
    have hA : ∀ y, ∀ t : y.base, (A'.pullback y).rank t = s := (L s).rank_eq
    have hS' : ∀ y, ∀ t : y.base, (S'.pullback y).rank t = n := fun y t =>
      (congrArg (fun F => F.rank t) (stackFiniteLocallyFree_pullback_pullback q S y)).trans
        (hS ((Pseudofunctor.CoGrothendieck.map q).obj y) t)
    have hsum : ∀ y, ∀ t : y.base, s + (B'.pullback y).rank t = n := by
      intro y t
      have h₁ : ((stackFiniteLocallyFree_biprod A' B').pullback y).rank t =
          (A'.pullback y).rank t + (B'.pullback y).rank t :=
        FiniteLocallyFreeSheaf.rank_biprod_apply _ _ _
      calc s + (B'.pullback y).rank t
          = (A'.pullback y).rank t + (B'.pullback y).rank t := by rw [hA y t]
        _ = n := h₁.symm.trans
            ((stackFiniteLocallyFree_rank_eq_of_iso e' y t).trans (hS' y t))
    have hB : ∀ y, ∀ t : y.base, (B'.pullback y).rank t = n - s := fun y t => by
      have := hsum y t
      omega
    have hn : s + (n - s) = n := by
      obtain ⟨g⟩ := nonempty_geometricPoint_of_hom (stackActionQuotientAtlasMap Tgrp
        (L s).locus.stack (L s).locus.action).left hp
      let := g.instField
      let y : (stackActionQuotient Tgrp (L s).locus.stack
          (L s).locus.action).X.toSchPseudofunctor.CoGrothendieck :=
        ⟨Spec (CommRingCat.of g.K), (g.point.app ⟨op _⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩
      have := hsum y (IsLocalRing.closedPoint g.K)
      omega
    have hE : ∀ y, ∀ t : y.base,
        ((stackFiniteLocallyFree_biprod A' B').pullback y).rank t = n := fun y t =>
      (stackFiniteLocallyFree_rank_eq_of_iso e' y t).trans (hS' y t)
    have hc : localizedEquivariantChernCap (L s).locus S' n =
        localizedEquivariantChernCap (L s).locus A' s *
          localizedEquivariantChernCap (L s).locus B' (n - s) := by
      calc localizedEquivariantChernCap (L s).locus S' n
          = localizedEquivariantChernCap (L s).locus
              (stackFiniteLocallyFree_biprod A' B') n :=
            (localizedEquivariantChernCap_eq_of_carrierIso (L s).locus
              (stackFiniteLocallyFree_biprod A' B') S' n hE hS' e' n).symm
        _ = localizedEquivariantChernCap (L s).locus
              (stackFiniteLocallyFree_biprod A' B') (s + (n - s)) := by rw [hn]
        _ = localizedEquivariantChernCap (L s).locus A' s *
              localizedEquivariantChernCap (L s).locus B' (n - s) :=
            localizedTopChernCap_biprod (L s).locus A' B' s (n - s) hA hB
    calc localizedRankwiseTopChernCap F A (localizedRankwiseTopChernCap F B (push s x))
        = localizedRankwiseTopChernCap F A (push s
            (localizedEquivariantChernCap (L s).locus B' (n - s) x)) :=
          congrArg _ (localizedRankwiseTopChernCap_pushforward_of_rank (L s).locus F
            (L s).inclusion (L s).proper B (n - s) hB x)
      _ = push s (localizedEquivariantChernCap (L s).locus A' s
            (localizedEquivariantChernCap (L s).locus B' (n - s) x)) :=
          localizedRankwiseTopChernCap_pushforward_of_rank (L s).locus F
            (L s).inclusion (L s).proper A s hA _
      _ = push s (localizedEquivariantChernCap (L s).locus S' n x) := by
          rw [hc, mul_apply_eq_comp]
      _ = _ := (localizedEquivariantChernCap_pushforward (L s).locus F (L s).inclusion
          (L s).proper S n x).symm
  · rw [localizedEquivariantChow_eq_zero_of_no_point (L s).locus hp x]
    simp only [map_zero]

/-- If a direct sum of two bundles has constant rank and its top Chern operator is invertible,
then the rankwise Euler operator of each summand is bijective. -/
theorem localizedRankwiseTopChernCap_bijective_of_summand (F : AffineEquivariantDMStack k r)
    (A B S : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (e : (stackFiniteLocallyFree_biprod A B).carrier ≅ S.carrier) (n : ℕ)
    (hS : ∀ x, ∀ t : x.base, (S.pullback x).rank t = n)
    (hu : IsUnit (localizedEquivariantChernCap F S n)) :
    Function.Bijective (localizedRankwiseTopChernCap F A) := by
  obtain ⟨w⟩ := stackFiniteLocallyFree_biprod_swap B A
  have h₁ := localizedRankwiseTopChernCap_comp_of_biprod F A B S e n hS
  have h₂ := localizedRankwiseTopChernCap_comp_of_biprod F B A S (w ≪≫ e) n hS
  have hb := (Module.End.isUnit_iff _).mp hu
  constructor
  · intro x y hxy
    refine hb.1 ?_
    rw [← h₂ x, ← h₂ y, hxy]
  · intro y
    obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨_, h₁ x⟩

end HodgeAtoms
