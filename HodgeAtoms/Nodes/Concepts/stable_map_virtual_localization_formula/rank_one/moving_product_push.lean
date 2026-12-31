module

public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.rank_projection
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- If the pullback of a bundle along a proper equivariant map is a sum of character twists,
its rankwise top Chern cap on a pushforward is computed by the product of the weight factors. -/
theorem localizedRankwiseTopChernCap_pushforward_movingWeightBundle
    (X F : AffineEquivariantDMStack k r) (f : X.action.action ⟶ F.action.action)
    (hf : IsProperMorphismDMStacks X.isDM F.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action F.stack F.action f))
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    {Z : StackInGroupoids.{u}} (π : StackInGroupoids.Hom (stackActionQuotient
      Tgrp X.stack X.action).X Z)
    (L : List (Fin r →₀ ℤ)) (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Z)
    (ρ : (Fin r →₀ ℤ) → ℕ) (hρ : ∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ)
    (e : (stackFiniteLocallyFree_pullback (equivariantQuotientMap X F f) N).carrier ≅
      (movingWeightBundle X π L (fun χ => B χ.val)).carrier)
    (z : LocalizedEquivariantChow X) :
    localizedRankwiseTopChernCap F N (localizedEquivariantChowPushforward X F f hf z) =
      localizedEquivariantChowPushforward X F f hf
        ((L.map fun χ => localizedEquivariantChowCap X
          (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π (B χ)) (ρ χ)
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
              (-χ)))).prod z) := by
  have hrk := movingWeightBundle_rank X π L (fun χ => B χ.val) (fun χ => ρ χ.val)
    (fun χ => hρ χ.val)
  have hrk' := fun v s => (stackFiniteLocallyFree_rank_eq_of_iso e v s).trans (hrk v s)
  refine (localizedRankwiseTopChernCap_pushforward_of_rank X F f hf N _ hrk' z).trans
    (congrArg (localizedEquivariantChowPushforward X F f hf) (LinearMap.congr_fun ?_ z))
  refine (localizedEquivariantChernCap_eq_of_carrierIso X _ _ _ hrk' hrk e _).trans ?_
  rw [localizedEquivariantChernCap_movingWeightBundle X π L (fun χ => B χ.val)
    (fun χ => ρ χ.val) (fun χ => hρ χ.val), ← localizedEquivariantChowCap_prod_list,
    ← List.prod_eq_foldr, List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
  rfl

end HodgeAtoms
