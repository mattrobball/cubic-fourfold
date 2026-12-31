module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Derivative

public section

/-- The derivative in the polynomial variable `u`, taken coefficientwise on a power series in `t`
with polynomial coefficients. -/
@[blueprint "def.coeffwise_u_derivative"]
noncomputable def coeffwiseUDerivative {R : Type*} [CommRing R]
    (G : PowerSeries (Polynomial R)) : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun k => Polynomial.derivative (PowerSeries.coeff k G)
