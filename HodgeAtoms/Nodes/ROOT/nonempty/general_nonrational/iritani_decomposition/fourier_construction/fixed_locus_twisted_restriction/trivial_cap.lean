module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.cap
public import HodgeAtoms.Nodes.«def».stack_layer.first_chern_pullback_trivial
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.pair_exists
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Mix[" F ", " a "]" =>
  EdidinGrahamStablePair.mixed a (stackActionQuotientForget Tgrp (F).stack (F).action)
local notation "toQ[" F ", " a "]" =>
  (EdidinGrahamStablePair.toQuotient a (stackActionQuotientForget Tgrp (F).stack (F).action)).left
local notation "cap[" F ", " N ", " s "]" =>
  equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
    equivariantOperationalChowClass_mem_ring F (Nat.cast s : ℤ) (equivariantChowChernClass F N s)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The localized first Chern cap of a trivialized line vanishes. -/
theorem localizedEquivariantChernCap_iso_unit (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (Quo[F]).X)
    (hN : ∀ x, ∀ t : x.base, (N.pullback x).rank t = 1)
    (iso : N.carrier ≅ (stackFiniteLocallyFree_unit (Quo[F]).X).carrier) :
    localizedEquivariantChernCap F N 1 = 0 := by
  have hz : cap[F, N, 1] = 0 := by
    refine equivariantChowEnd_ext_of_transfer F 1 _ _ fun v hF a ha x => ?_
    have hM : IsSeparatedDMFiniteType (Mix[F, a]) := (F.comparisons v).mixedDM a
    have hr (x : (Mix[F, a]).X.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
        ((stackFiniteLocallyFree_pullback toQ[F, a] N).pullback x).rank t = 1 :=
      hN ((Pseudofunctor.CoGrothendieck.map toQ[F, a]).obj x) t
    obtain ⟨e₁⟩ := stackFiniteLocallyFree_pullback_iso_unit toQ[F, a] N iso
    obtain ⟨e₂⟩ := stackFiniteLocallyFree_toEtale_nonempty_iso e₁
    obtain ⟨e₃⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := (Mix[F, a]).X)
    have := etaleSite_hasBinaryProducts (Mix[F, a]).X hM.1
    have hu : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (Mix[F, a]).X.toSchPseudofunctor)
        (SheafOfModules.unit (structureSheaf (Mix[F, a]).X.toSchPseudofunctor)) :=
      TauCeti.SheafOfModules.IsInvertible.of_iso (R := structureSheaf (Mix[F, a]).X.toSchPseudofunctor)
        (TauCeti.SheafOfModules.freePUnitIsoUnit (structureSheaf (Mix[F, a]).X.toSchPseudofunctor))
    have h0 := (chernOperationsDMStacks_rank_one (Mix[F, a]) hM _ hr _
      (e₂ ≪≫ e₃) _ x).1.trans (firstChernChowOperation_unit_eq_zero _ hM _ x)
    refine (equivariantOpCap_stablePairTransfer F hF a N 1 1 hN hM hr
      (v + a.pair.dimension - r) (by omega) x).trans ?_
    have ht := chernOperationTotal_lof (Mix[F, a]) hM _ 1 hr 1 _ x
    rw [h0, map_zero] at ht
    exact (congrArg (stablePairTransfer F hF a) ht).trans (map_zero _)
  apply LinearMap.ext
  intro z
  induction z using LocalizedEquivariantChow.inductionOn with
  | tmul coeff x =>
    rw [localizedEquivariantChernCap_eq, localizedEquivariantChowCap_tmul, hz]
    exact LocalizedEquivariantChow.tmul_zero F coeff
  | add x y h₁ h₂ => rw [map_add, h₁, h₂, map_add]

end HodgeAtoms.Stack
