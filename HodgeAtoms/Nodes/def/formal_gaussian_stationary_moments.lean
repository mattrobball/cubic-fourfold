module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

public section

@[blueprint "def.formal_gaussian_stationary_moments"]
noncomputable def formalGaussianStationaryMoments {R : Type _} [Semiring R]
    (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff (2 * n) f * (Nat.doubleFactorial (2 * n - 1) : R)

end
