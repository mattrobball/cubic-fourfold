module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward satisfies the projection formula on character-localized
equivariant Chow homology, including classes with character denominators. -/
@[blueprint "localized_equivariant_chow_proper_cap"]
theorem localizedEquivariantChowProperCap {k : Type u} [Field k] {r : ℕ}
    (X Y : AffineEquivariantDMStack k r) (f : X.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action Y.stack Y.action f))
    (c : equivariantOperationalChowRing Y) (x : LocalizedEquivariantChow X) :
    localizedEquivariantChowCap Y c (localizedEquivariantChowPushforward X Y f hf x) =
      localizedEquivariantChowPushforward X Y f hf
        (localizedEquivariantChowCap X (equivariantOpPullback f c) x) := by
  induction x using LocalizedEquivariantChow.inductionOn with
  | tmul b y =>
    simp only [localizedEquivariantChowCap_tmul, localizedEquivariantChowPushforward_tmul]
    exact congrArg (LocalizedEquivariantChow.tmul Y b)
      (equivariantChowProperCap X Y f hf c y)
  | add u v hu hv => simp only [map_add, hu, hv]

end HodgeAtoms.Stack
