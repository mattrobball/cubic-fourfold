module

public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap

public section

namespace HodgeAtoms.Stack

universe u

/-- Computation lemma for `localizedEquivariantChowCap` (defined solely by scalar
extension): its value on the pure tensor `b ⊗ x` is `b ⊗ (c ∩ x)`. This is the cap
instance of `LocalizedEquivariantChow.baseChange_tmul`; the definition states only
the scalar-extension construction, so callers rewrite this value without unfolding
that construction. -/
theorem localizedEquivariantChowCap_tmul {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (c : equivariantOperationalChowRing X)
    (b : Localization (equivariantChowDenominators.{u} r))
    (x : equivariantChowTotalModule X) :
    localizedEquivariantChowCap X c (LocalizedEquivariantChow.tmul X b x) =
      LocalizedEquivariantChow.tmul X b (equivariantOpCap X c x) := by
  exact LocalizedEquivariantChow.baseChange_tmul X X _ _ _

end HodgeAtoms.Stack
