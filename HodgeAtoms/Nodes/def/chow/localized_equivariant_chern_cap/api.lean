module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
import all HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem localizedEquivariantChernCap_eq {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X) (j : ℕ) :
    localizedEquivariantChernCap X E j =
      localizedEquivariantChowCap X
        ⟨_, equivariantOperationalChowClass_mem_ring X (j : ℤ) (equivariantChowChernClass X E j)⟩ := by
  rfl

end HodgeAtoms.Stack
