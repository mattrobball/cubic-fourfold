module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_operational_chow_class_mem_ring
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The cap of a homogeneous class with the equivariant Chern class of `N`, computed at a good
pair. -/
theorem equivariantOpCap_chernClass_lof (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X) (s : ℕ)
    (v : ℤ) (hF : Nonempty (GeometricPoint F.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) r v F.toStackOver.chowDimension)
    (ha : F.toStackOver.chowDimension - (v - (s : ℤ)) < (a.codim : ℤ))
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)))
    (hr : ∀ (x : (a.mixed (stackActionQuotientForget Tgrp F.stack
        F.action)).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (a.toQuotient
        (stackActionQuotientForget Tgrp F.stack F.action)).left N).pullback x).rank t = s)
    (hdeg : v + a.pair.dimension - r - (s : ℤ) = v - (s : ℤ) + a.pair.dimension - r)
    (y : EquivariantChowGroup F v) :
    equivariantOpCap F ⟨(equivariantChowChernClass F N s).val,
        equivariantOperationalChowClass_mem_ring F (s : ℤ) (equivariantChowChernClass F N s)⟩
        (inc[F, v] y) =
      inc[F, v - (s : ℤ)] ((equivariantChowEval F (v - (s : ℤ)) hF
          ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm
        (rationalChowReindex (X := (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X)
          hdeg (chernOperationsDMStacks _ hM (stackFiniteLocallyFree_pullback (a.toQuotient
            (stackActionQuotientForget Tgrp F.stack F.action)).left N) s hr s
              (v + a.pair.dimension - r) (equivariantChowEval F v hF a y)))) := by
  have hspec := Classical.choose_spec (equivariantChernOperations_compatible (K := k))
  have hOrd := hspec.1 _ hM (stackFiniteLocallyFree_pullback (a.toQuotient
      (stackActionQuotientForget Tgrp F.stack F.action)).left N) s (v + a.pair.dimension - r) s hr
  -- the class is evaluated at the test object given by the identity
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
  -- the map of quotients given by the identity is isomorphic to the identity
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
