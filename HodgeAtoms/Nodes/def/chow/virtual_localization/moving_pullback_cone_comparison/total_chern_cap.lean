module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap_public.equivariantChowProperCap
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Capping with a Chern class of a pulled back bundle and pushing forward is pushing forward and
capping with the Chern class of the bundle, on total equivariant Chow homology. -/
theorem totalMap_chernCap_pullback {Z F : AffineEquivariantDMStack k r}
    (f : Z.action.action ⟶ F.action.action)
    (hf : IsProperMorphismDMStacks Z.isDM F.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action F.stack F.action f))
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X) (n : ℕ)
    (x : equivariantChowTotalModule Z) :
    equivariantChowTotalMap Z F id (equivariantChowPushforward Z F f hf)
      (equivariantOpCap Z ⟨(equivariantChowChernClass Z
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F f) N) n).val,
        equivariantOperationalChowClass_mem_ring Z n (equivariantChowChernClass Z
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F f) N) n)⟩ x) =
    equivariantOpCap F ⟨(equivariantChowChernClass F N n).val,
        equivariantOperationalChowClass_mem_ring F n (equivariantChowChernClass F N n)⟩
      (equivariantChowTotalMap Z F id (equivariantChowPushforward Z F f hf) x) := by
  have hpull : equivariantOpPullback f
        ⟨(equivariantChowChernClass F N n).val,
          equivariantOperationalChowClass_mem_ring F n (equivariantChowChernClass F N n)⟩ =
      ⟨(equivariantChowChernClass Z
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F f) N) n).val,
        equivariantOperationalChowClass_mem_ring Z n (equivariantChowChernClass Z
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F f) N) n)⟩ := by
    have h := equivariantOpPullback_equivariantChowChernClass F Z f N n
    have e1 : (⟨(equivariantChowChernClass F N n).val,
          Algebra.subset_adjoin (Set.mem_iUnion_of_mem (n : ℤ)
            (SetLike.mem_coe.mpr (equivariantChowChernClass F N n).property))⟩ :
          equivariantOperationalChowRing F) =
        ⟨(equivariantChowChernClass F N n).val,
          equivariantOperationalChowClass_mem_ring F n
            (equivariantChowChernClass F N n)⟩ := Subtype.ext rfl
    have e2 : (⟨(equivariantChowChernClass Z
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp Z.stack F.stack Z.action F.action f).left N) n).val,
          Algebra.subset_adjoin (Set.mem_iUnion_of_mem (n : ℤ)
            (SetLike.mem_coe.mpr (equivariantChowChernClass Z
              (stackFiniteLocallyFree_pullback
                (stackActionQuotientMap Tgrp Z.stack F.stack Z.action F.action f).left
                N) n).property))⟩ : equivariantOperationalChowRing Z) =
        ⟨(equivariantChowChernClass Z
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F f) N) n).val,
          equivariantOperationalChowClass_mem_ring Z n (equivariantChowChernClass Z
            (stackFiniteLocallyFree_pullback (equivariantQuotientMap Z F f) N) n)⟩ :=
      Subtype.ext rfl
    rw [← e1, ← e2]
    exact h
  symm
  rw [← hpull]
  exact equivariantChowProperCap Z F f hf _ x

end HodgeAtoms
