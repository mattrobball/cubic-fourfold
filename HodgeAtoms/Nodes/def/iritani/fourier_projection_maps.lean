module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
public import Mathlib.Basic.Complex.Basic

public noncomputable section

namespace HodgeAtoms

/-- Degreewise linear maps from the quotient limits of a filtered graded source: an
isomorphism in degree zero to the first target, a map of degree zero to the second, and
`r - 1` maps of degree `-r` to the third. -/
@[blueprint "fourier_projection_maps"]
structure FourierProjectionMaps {V VT VB VZ : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommMonoid VT] [Module ℂ VT]
    [AddCommMonoid VB] [Module ℂ VB] [AddCommMonoid VZ] [Module ℂ VZ]
    (G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w))
    (XT : ℤ → Submodule ℂ VT) (XB : ℤ → Submodule ℂ VB) (ZB : ℤ → Submodule ℂ VZ) (r : ℕ) where
  /-- The isomorphism to the blowup target. -/
  blowup : ∀ w, (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim
    ≃ₗ[ℂ] XT w
  /-- The map to the base target. -/
  base : ∀ w, (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim
    →ₗ[ℂ] XB w
  /-- The map to the center target in each branch. -/
  center : Fin (r - 1) → ∀ w,
    (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim
      →ₗ[ℂ] ZB (w - r)

end HodgeAtoms
