module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli

public section

/-- The formal Bernoulli correction series
`∑_{m ≥ 1} B_(2m) / (2m(2m-1)) X^(2m-1)` over `ℚ`, with Mathlib's Bernoulli
numbers (in particular `B₁ = -1/2`). Its coefficient at an odd `n` is obtained
from the coefficient `B_(n+1)/(n+1)!` of Mathlib's `bernoulliPowerSeries`,
rescaled by `(n-1)!`; its even coefficients vanish. -/
@[blueprint "change.e1ecdafdb0a7c697f74907cc"]
noncomputable def bernoulliCorrectionSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if Odd n then
      PowerSeries.coeff (n + 1) (bernoulliPowerSeries ℚ) * (Nat.factorial (n - 1) : ℚ)
    else 0

