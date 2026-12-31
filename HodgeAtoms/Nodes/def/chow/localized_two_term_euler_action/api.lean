module

public import HodgeAtoms.Nodes.«def».chow.localized_two_term_euler_action

import all HodgeAtoms.Nodes.«def».chow.localized_two_term_euler_action

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private theorem localizedTwoTermEulerAction_congr_aux {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (N₀ N₀' N₁ N₁' : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (r₀ r₀' r₁ r₁' : ℕ)
    (rank₀ : ∀ x, ∀ t : x.base, (N₀.pullback x).rank t = r₀)
    (rank₀' : ∀ x, ∀ t : x.base, (N₀'.pullback x).rank t = r₀')
    (rank₁ : ∀ x, ∀ t : x.base, (N₁.pullback x).rank t = r₁)
    (rank₁' : ∀ x, ∀ t : x.base, (N₁'.pullback x).rank t = r₁')
    (h₀ : IsUnit (localizedEquivariantChernCap X N₀ r₀))
    (h₀' : IsUnit (localizedEquivariantChernCap X N₀' r₀'))
    (h₁ : IsUnit (localizedEquivariantChernCap X N₁ r₁))
    (h₁' : IsUnit (localizedEquivariantChernCap X N₁' r₁'))
    (e₀ : h₀.unit = h₀'.unit) (e₁ : h₁.unit = h₁'.unit) :
    localizedTwoTermEulerAction X N₀ N₁ r₀ r₁ rank₀ rank₁ h₀ h₁ =
      localizedTwoTermEulerAction X N₀' N₁' r₀' r₁' rank₀' rank₁' h₀' h₁' := by
  rw [localizedTwoTermEulerAction, localizedTwoTermEulerAction, e₀, e₁]

/-- The Euler automorphism is determined by the units of its two top Chern caps: equal unit
values give equal Euler automorphisms, for any presentations and ranks. -/
theorem localizedTwoTermEulerAction_congr {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (N₀ N₀' N₁ N₁' : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (r₀ r₀' r₁ r₁' : ℕ)
    (rank₀ : ∀ x, ∀ t : x.base, (N₀.pullback x).rank t = r₀)
    (rank₀' : ∀ x, ∀ t : x.base, (N₀'.pullback x).rank t = r₀')
    (rank₁ : ∀ x, ∀ t : x.base, (N₁.pullback x).rank t = r₁)
    (rank₁' : ∀ x, ∀ t : x.base, (N₁'.pullback x).rank t = r₁')
    (h₀ : IsUnit (localizedEquivariantChernCap X N₀ r₀))
    (h₀' : IsUnit (localizedEquivariantChernCap X N₀' r₀'))
    (h₁ : IsUnit (localizedEquivariantChernCap X N₁ r₁))
    (h₁' : IsUnit (localizedEquivariantChernCap X N₁' r₁'))
    (e₀ : h₀.unit = h₀'.unit) (e₁ : h₁.unit = h₁'.unit) :
    localizedTwoTermEulerAction X N₀ N₁ r₀ r₁ rank₀ rank₁ h₀ h₁ =
      localizedTwoTermEulerAction X N₀' N₁' r₀' r₁' rank₀' rank₁' h₀' h₁' :=
  localizedTwoTermEulerAction_congr_aux X N₀ N₀' N₁ N₁' r₀ r₀' r₁ r₁'
    rank₀ rank₀' rank₁ rank₁' h₀ h₀' h₁ h₁' e₀ e₁

end HodgeAtoms.Stack
