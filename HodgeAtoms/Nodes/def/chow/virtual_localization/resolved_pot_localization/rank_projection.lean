module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_range
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- On any proper pushforward where the pulled back bundle has constant rank,
the rankwise cap acts by the corresponding ordinary equivariant Chern cap. -/
theorem localizedRankwiseTopChernCap_pushforward_of_rank
    (X F : AffineEquivariantDMStack k r) (f : X.action.action ⟶ F.action.action)
    (hf : IsProperMorphismDMStacks X.isDM F.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action F.stack F.action f))
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (s : ℕ) (hr : ∀ x, ∀ t : x.base,
      ((stackFiniteLocallyFree_pullback (equivariantQuotientMap X F f) N).pullback x).rank t = s)
    (z : LocalizedEquivariantChow X) :
    localizedRankwiseTopChernCap F N (localizedEquivariantChowPushforward X F f hf z) =
      localizedEquivariantChowPushforward X F f hf (localizedEquivariantChernCap X
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap X F f) N) s z) := by
  let L := equivariantRankLocus F N s
  have htotal : ∀ x : ⨁ i : ℤ, EquivariantChowGroup X i,
      ∃ y, equivariantChowTotalMap L.locus F id
        (equivariantChowPushforward L.locus F L.inclusion L.proper) y =
          equivariantChowTotalMap X F id (equivariantChowPushforward X F f hf) x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (map_zero (equivariantChowTotalMap X F id
        (equivariantChowPushforward X F f hf))).symm
    | add x y hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      refine ⟨v + w, ?_⟩
      rw [map_add, hv, hw]
      exact (map_add (equivariantChowTotalMap X F id
        (equivariantChowPushforward X F f hf)) x y).symm
    | of i u =>
      obtain ⟨v, hv⟩ := equivariantChowPushforward_range_rankLocus X F f hf N s hr i u
      refine ⟨DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup L.locus j) i v, ?_⟩
      rw [← DirectSum.lof_eq_of ℚ ℤ (fun j => EquivariantChowGroup X j) i u,
        equivariantChowTotalMap_lof, equivariantChowTotalMap_lof]
      exact congrArg (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup F j) i) hv
  have hrange : ∃ y, localizedEquivariantChowPushforward L.locus F L.inclusion L.proper y =
      localizedEquivariantChowPushforward X F f hf z := by
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul b x =>
      obtain ⟨y, hy⟩ := htotal x
      exact ⟨LocalizedEquivariantChow.tmul L.locus b y, by
        rw [localizedEquivariantChowPushforward_tmul, localizedEquivariantChowPushforward_tmul, hy]⟩
    | add x y hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨v + w, by rw [map_add, map_add, hv, hw]⟩
  obtain ⟨w, hw⟩ := hrange
  rw [← localizedEquivariantChernCap_pushforward X F f hf N s z, ← hw]
  exact (localizedRankwiseTopChernCap_push F N s w).trans
    (localizedEquivariantChernCap_pushforward L.locus F L.inclusion L.proper N s w).symm

end HodgeAtoms
