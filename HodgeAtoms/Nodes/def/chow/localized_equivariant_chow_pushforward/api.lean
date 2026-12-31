module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Computation lemma for `localizedEquivariantChowPushforward`, which the definition
node states only as scalar extension of the total equivariant pushforward (viewed as
linear for the cap-induced coefficient actions), reserving its value on pure tensors
to this lemma: its value on `LocalizedEquivariantChow.tmul X b x` is the pure tensor
`LocalizedEquivariantChow.tmul Y b` of the total equivariant pushforward of `x`. The
proof is the general scalar-extension rule `LocalizedEquivariantChow.baseChange_tmul`
applied directly, so callers rewrite this value without unfolding the construction. -/
theorem localizedEquivariantChowPushforward_tmul {k : Type u} [Field k] {r : ℕ}
    (X Y : AffineEquivariantDMStack k r) (f : X.action.action ⟶ Y.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        X.stack X.action Y.stack Y.action f))
    (b : Localization (equivariantChowDenominators.{u} r))
    (x : equivariantChowTotalModule X) :
    localizedEquivariantChowPushforward X Y f hf (LocalizedEquivariantChow.tmul X b x) =
      LocalizedEquivariantChow.tmul Y b
        (equivariantChowTotalMap X Y id (equivariantChowPushforward X Y f hf) x) := by
  exact LocalizedEquivariantChow.baseChange_tmul X Y _ _ _

end HodgeAtoms.Stack
