module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient

import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import Mathlib.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Cap of a homogeneous equivariant class with the `s`-th equivariant Chern class of a bundle
`N` of constant rank `rN`, computed at a good pair for `v` that is stable for `v - s`. -/
theorem equivariantOpCap_chernClass_lof_gen (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (rN s : ℕ)
    (hrN : ∀ (x : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (N.pullback x).rank t = rN)
    (v : ℤ) (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (ha : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)))
    (hr : ∀ (x : (a.mixed (stackActionQuotientForget Tgrp F.stack
        F.action)).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (a.toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N).pullback x).rank t = rN)
    (hdeg : v + a.pair.dimension - r - (s : ℤ) = v - (s : ℤ) + a.pair.dimension - r)
    (y : EquivariantChowGroup F v) :
    equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
        equivariantOperationalChowClass_mem_ring F (s : ℤ) (equivariantChowChernClass F N s)⟩
        (inc[F, v] y) =
      inc[F, v - (s : ℤ)] ((equivariantChowEval F (v - (s : ℤ)) hF
          ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
        (rationalChowReindex (X := (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X)
          hdeg (chernOperationsDMStacks _ hM (stackFiniteLocallyFree_pullback (a.toQuotient
            (stackActionQuotientForget Tgrp F.stack F.action)).left N) rN hr s
              (v + a.pair.dimension - r) (equivariantChowEval F v hF a y)))) := by
  have hspec := Classical.choose_spec (equivariantChernOperations_compatible (K := k))
  have hOrd := hspec.1 _ hM (stackFiniteLocallyFree_pullback (a.toQuotient
      (stackActionQuotientForget Tgrp F.stack F.action)).left N) s (v + a.pair.dimension - r) rN hr
  have hcap : equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
        equivariantOperationalChowClass_mem_ring F (s : ℤ) (equivariantChowChernClass F N s)⟩
        (inc[F, v] y) = (equivariantChowChernClass F N s).val
          (EquivariantChowTest.mk F (𝟙 F.action.action)) (inc[F, v] y) := rfl
  have hEval := Classical.choose_spec (equivariantChowChernClass_exists F N s)
    (EquivariantChowTest.mk F (𝟙 F.action.action)) v hF a ha y
  refine hcap.trans ((congrArg (fun c => c.val (EquivariantChowTest.mk F (𝟙 F.action.action))
    (inc[F, v] y)) (equivariantChowChernClass_eq_choose F N s)).trans (hEval.trans ?_))
  refine congrArg (inc[F, v - (s : ℤ)]) (congrArg (equivariantChowEval F (v - (s : ℤ)) hF
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
    (congrArg (rationalChowReindex (X := (a.mixed
      (stackActionQuotientForget Tgrp F.stack F.action)).X) hdeg) ?_))
  obtain ⟨σ⟩ := stackActionQuotientMap_id_iso Tgrp F.stack F.action
  obtain ⟨e⟩ := pullback_carrier_iso_of_modification
    ((Bicategory.whiskerLeftIso (show (a.mixed (stackActionQuotientForget Tgrp F.stack
        F.action)).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor from (a.toQuotient
          (stackActionQuotientForget Tgrp F.stack F.action)).left) σ) ≪≫
      Bicategory.rightUnitor _).symm N
  exact (LinearMap.congr_fun (hspec.2.2.2.2 _ hM _ _ s (v + a.pair.dimension - r) ⟨e⟩) _).trans
    (LinearMap.congr_fun hOrd _)

end HodgeAtoms.Stack
