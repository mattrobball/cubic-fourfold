module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import all HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

public noncomputable section

open scoped Classical BigOperators
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H

/-- The difference of scalar exponents is `log Del_e - log Del_0`. -/
theorem scalarRatioExponent_eq (e : R0) :
    scalarRatioExponent e = scalarDelExponent e - scalarDelExponent 0 := by
  rfl

/-- The coefficient formula for the ratio exponent `log (Del_e / Del_0)`. -/
theorem scalarRatioExponent_coeff (e : R0) (n : ℕ) :
    PowerSeries.coeff n (scalarRatioExponent e) =
      if n = 0 then 0
      else
        (algebraMap ℚ R0 (((n : ℚ) * ((n + 1 : ℕ) : ℚ))⁻¹)) *
          LaurentPolynomial.T (n : ℤ) *
            (Polynomial.aeval (e * LaurentPolynomial.T (-1 : ℤ))
                (Polynomial.bernoulli (n + 1)) -
              algebraMap ℚ R0 (bernoulli (n + 1))) := by
  rw [scalarRatioExponent_eq, map_sub, scalarDelExponent_coeff,
    scalarDelExponent_zero_coeff]
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn, if_pos hn, sub_self]
  · rw [if_neg hn, if_neg hn, if_neg hn]
    ring

/-- `scalarU e` is the exponential of `log Del_0 - log Del_e`. -/
theorem scalarU_eq_exp (e : R0) :
    scalarU e =
      (PowerSeries.exp R0).subst
        (scalarDelExponent 0 - scalarDelExponent e) := by
  rfl

end HodgeAtoms
