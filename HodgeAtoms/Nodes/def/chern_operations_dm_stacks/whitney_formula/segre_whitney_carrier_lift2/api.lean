module

public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift2
import all HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift2

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CarrierLift

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

theorem etaleMap_carrierMap_val_app
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (etaleMap_carrierMap Y hY M N hM hN φ).val.app (op x) =
      etaleMap_carrierMap_app Y hY M N hM hN φ x := by
  rfl

end CarrierLift

end HodgeAtoms.Stack
