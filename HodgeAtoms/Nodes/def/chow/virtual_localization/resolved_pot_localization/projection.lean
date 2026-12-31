module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_proper_cap
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Projection formula for localized equivariant Chern caps along a proper map. -/
theorem localizedEquivariantChernCap_pushforward {k : Type u} [Field k] {r : ℕ}
    (X Y : AffineEquivariantDMStack k r) (f : X.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action Y.stack Y.action f))
    (E : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) Y.stack Y.action).X)
    (j : ℕ) (z : LocalizedEquivariantChow X) :
    localizedEquivariantChernCap Y E j (localizedEquivariantChowPushforward X Y f hf z) =
      localizedEquivariantChowPushforward X Y f hf
        (localizedEquivariantChernCap X
          (stackFiniteLocallyFree_pullback (equivariantQuotientMap X Y f) E) j z) := by
  rw [localizedEquivariantChernCap_eq, localizedEquivariantChernCap_eq,
    localizedEquivariantChowProperCap]
  exact congrArg (fun c : equivariantOperationalChowRing X =>
    localizedEquivariantChowPushforward X Y f hf (localizedEquivariantChowCap X c z))
      (equivariantOpPullback_equivariantChowChernClass Y X f E j)

end HodgeAtoms.Stack
