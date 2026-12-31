module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace HodgeAtoms

/-- After translation in the normal variable h and cancellation at h = 0,
the positive modes evaluate a regular coefficient and the mode −k reads its
residue at −kz. The chamber variable is U = S_Y^(1/c_Y). -/
@[blueprint "fixed_divisor_discrete_modes"]
noncomputable def fixedDivisorDiscreteModes
    {R : Type*} [CommRing R] [Algebra ℚ R] (z : Rˣ)
    (p : Polynomial R) (a : ℕ+ →₀ R) : LaurentSeries R := by
  let zInv : R := ↑(z⁻¹)
  let regular : PowerSeries R := PowerSeries.mk fun n =>
    let value := p.eval ((n : R) * (z : R)) +
      a.sum (fun k b => b * zInv * algebraMap ℚ R ((n : ℚ) + k.val)⁻¹)
    value * zInv ^ n * algebraMap ℚ R (n.factorial : ℚ)⁻¹
  let principal := a.sum fun k b =>
    HahnSeries.single (-(k.val : ℤ))
      (b * ((k.val - 1).factorial : R) * (-(z : R)) ^ (k.val - 1))
  exact HahnSeries.ofPowerSeries ℤ R regular + principal

end HodgeAtoms
