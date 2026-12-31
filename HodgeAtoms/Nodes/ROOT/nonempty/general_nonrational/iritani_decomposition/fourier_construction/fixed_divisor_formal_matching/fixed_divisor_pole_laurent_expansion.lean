module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace HodgeAtoms

/-- Expand a fixed-divisor partial fraction at λ = ∞, using the normal root
h = wλ + ρ. All residue coefficients are taken with respect to h. -/
@[blueprint "fixed_divisor_pole_laurent_expansion"]
noncomputable def fixedDivisorPoleLaurentExpansion
    {R : Type*} [CommRing R] (w z : Rˣ) (ρ : R)
    (p : Polynomial R) (a : ℕ+ →₀ R) : LaurentSeries R := by
  let lambdaVar : LaurentSeries R := HahnSeries.single (-1) 1
  let h := HahnSeries.C (w : R) * lambdaVar + HahnSeries.C ρ
  let poles := a.sum fun k b =>
    let shifted : PowerSeries R := PowerSeries.C (w : R) +
      PowerSeries.C (ρ + (k.val : R) * (z : R)) * PowerSeries.X
    HahnSeries.ofPowerSeries ℤ R
      (PowerSeries.C b * PowerSeries.X * PowerSeries.invOfUnit shifted w)
  exact p.eval₂ HahnSeries.C h + poles

end HodgeAtoms
