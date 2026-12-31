module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Scaling a pure tensor in the second factor by `f r` (for a ring map `f : R -> S`)
scales the outer pure tensor over `R` by `r`, when the `R`-action on `X ⊗[S] Y` is
restriction along `f`. -/
@[blueprint "weakly_regular_top_ext_tmul_scale"]
theorem weaklyRegularTopExtTmulScale {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) {X Y L : Type u}
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    [AddCommGroup L] [Module R L] [Module R (X ⊗[S] Y)]
    (hsmul : ∀ (r : R) (z : X ⊗[S] Y), r • z = f r • z)
    (x : X) (y : Y) (r : R) (l : L) :
    ((x ⊗ₜ[S] (f r • y)) ⊗ₜ[R] l) = r • ((x ⊗ₜ[S] y) ⊗ₜ[R] l) := by
  rw [TensorProduct.tmul_smul, ← hsmul r (x ⊗ₜ[S] y), TensorProduct.smul_tmul']

end HodgeAtoms
