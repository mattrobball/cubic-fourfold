module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import StacksFrontier.RingTheory.Polynomial.CurveDerivation

public section

/-- The derivative in the inner polynomial variable, taken coefficientwise on a polynomial
in the outer variable: the coefficient of `X^i` is the inner derivative of the coefficient
of `X^i`. -/
@[blueprint "def.inner_coefficient_derivative"]
noncomputable def innerCoefficientDerivative {R : Type*} [CommRing R]
    (P : Polynomial (Polynomial R)) : Polynomial (Polynomial R) :=
  Stacks.Polynomial.Bivariate.derivX P

theorem innerCoefficientDerivative_coeff {R : Type*} [CommRing R]
    (P : Polynomial (Polynomial R)) (i : ℕ) :
    (innerCoefficientDerivative P).coeff i = Polynomial.derivative (P.coeff i) := by
  unfold innerCoefficientDerivative
  exact Stacks.Polynomial.Bivariate.coeff_derivX P i

/-- The derivative in the inner polynomial variable `r`, taken coefficientwise on a power
series in `t` whose coefficients are polynomials in `u` over `R[r]`: the `t^k`-coefficient
is the inner derivative of the `t^k`-coefficient. -/
@[blueprint "def.coeffwise_inner_derivative"]
noncomputable def coeffwiseInnerDerivative {R : Type*} [CommRing R]
    (G : PowerSeries (Polynomial (Polynomial R))) :
    PowerSeries (Polynomial (Polynomial R)) :=
  PowerSeries.mk fun k => innerCoefficientDerivative (PowerSeries.coeff k G)
