module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Euler automorphism of a presented virtual difference whose two top Chern caps
are units. Multiplication of endomorphisms is composition. -/
@[blueprint "localized_two_term_euler_action"]
def localizedTwoTermEulerAction {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (r₀ r₁ : ℕ)
    (_rank₀ : ∀ x, ∀ t : x.base, (N₀.pullback x).rank t = r₀)
    (_rank₁ : ∀ x, ∀ t : x.base, (N₁.pullback x).rank t = r₁)
    (h₀ : IsUnit (localizedEquivariantChernCap X N₀ r₀))
    (h₁ : IsUnit (localizedEquivariantChernCap X N₁ r₁)) :
    (Module.End (Localization (equivariantChowDenominators.{u} r))
      (LocalizedEquivariantChow X))ˣ :=
  h₀.unit * h₁.unit⁻¹

end HodgeAtoms.Stack
