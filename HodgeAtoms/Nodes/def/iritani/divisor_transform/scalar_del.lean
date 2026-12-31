module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_basic
public import Mathlib.NumberTheory.BernoulliPolynomials
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)

/-- `z * z^{-1} = 1` in `H[z,z⁻¹]`, where `z = T 1`. -/
theorem laurentT_one_mul_neg_one :
    (LaurentPolynomial.T (1 : ℤ) : R0) * LaurentPolynomial.T (-1 : ℤ) = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num

/-- The formal logarithm of the scalar QRR twist `Del_e`, as a power series in `X = L⁻¹`:
its coefficient of `X^k` is `B_{k+1}(e/z) z^k / (k(k+1))` for `k ≥ 1`. -/
def scalarDelExponent (e : R0) : PowerSeries R0 :=
  PowerSeries.mk fun k =>
    if k = 0 then 0
    else
      (algebraMap ℚ R0 (((k : ℚ) * ((k + 1 : ℕ) : ℚ))⁻¹)) *
        LaurentPolynomial.T (k : ℤ) *
          Polynomial.aeval (e * LaurentPolynomial.T (-1 : ℤ))
            (Polynomial.bernoulli (k + 1))

theorem scalarDelExponent_coeff (e : R0) (k : ℕ) :
    PowerSeries.coeff k (scalarDelExponent e) =
      if k = 0 then 0
      else
        (algebraMap ℚ R0 (((k : ℚ) * ((k + 1 : ℕ) : ℚ))⁻¹)) *
          LaurentPolynomial.T (k : ℤ) *
            Polynomial.aeval (e * LaurentPolynomial.T (-1 : ℤ))
              (Polynomial.bernoulli (k + 1)) := by
  rw [scalarDelExponent, PowerSeries.coeff_mk]

/-- Evaluation of a Bernoulli polynomial at `0` is the Bernoulli number. -/
theorem aeval_zero_bernoulli (n : ℕ) :
    Polynomial.aeval (0 : R0) (Polynomial.bernoulli n) =
      algebraMap ℚ R0 (bernoulli n) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
  have h0 : (Polynomial.bernoulli n).coeff 0 = bernoulli n := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.bernoulli_eval_zero]
  rw [h0]

theorem scalarDelExponent_zero_coeff (k : ℕ) :
    PowerSeries.coeff k (scalarDelExponent (0 : R0)) =
      if k = 0 then 0
      else
        (algebraMap ℚ R0 (((k : ℚ) * ((k + 1 : ℕ) : ℚ))⁻¹)) *
          LaurentPolynomial.T (k : ℤ) * algebraMap ℚ R0 (bernoulli (k + 1)) := by
  rw [scalarDelExponent_coeff]
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, zero_mul, aeval_zero_bernoulli]

/-- The difference of scalar exponents: `log (Del_e / Del_0)`. -/
def scalarRatioExponent (e : R0) : PowerSeries R0 :=
  scalarDelExponent e - scalarDelExponent 0

/-- The scalar QRR twist `Del_e = exp(scalarDelExponent e)`. -/
def scalarDel (e : R0) : PowerSeries R0 :=
  (PowerSeries.exp R0).subst (scalarDelExponent e)

/-- The scalar unit `u = Del_0 / Del_e = exp(log Del_0 - log Del_e)`. -/
def scalarU (e : R0) : PowerSeries R0 :=
  (PowerSeries.exp R0).subst (scalarDelExponent 0 - scalarDelExponent e)

theorem scalarRatioExponent_constantCoeff (e : R0) :
    PowerSeries.constantCoeff (scalarRatioExponent e) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff 0 (scalarDelExponent e - scalarDelExponent 0) = 0
  rw [map_sub, scalarDelExponent_coeff, scalarDelExponent_coeff, if_pos rfl, if_pos rfl, sub_self]

theorem scalarDel_constantCoeff (e : R0) :
    PowerSeries.constantCoeff (scalarDel e) = 1 := by
  unfold scalarDel
  apply PowerSeries.constantCoeff_subst_exp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scalarDelExponent_coeff, if_pos rfl]

theorem scalarU_constantCoeff (e : R0) :
    PowerSeries.constantCoeff (scalarU e) = 1 := by
  unfold scalarU
  apply PowerSeries.constantCoeff_subst_exp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
    scalarDelExponent_coeff, scalarDelExponent_coeff, if_pos rfl, if_pos rfl, sub_self]

/-- `u * Del_e = Del_0`. -/
theorem scalarU_mul_scalarDel (e : R0) :
    scalarU e * scalarDel e = scalarDel 0 := by
  unfold scalarU scalarDel
  have h1 : PowerSeries.HasSubst (scalarDelExponent (0 : R0) - scalarDelExponent e) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
        scalarDelExponent_coeff, scalarDelExponent_coeff, if_pos rfl, if_pos rfl, sub_self])
  have h2 : PowerSeries.HasSubst (scalarDelExponent e) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scalarDelExponent_coeff,
        if_pos rfl])
  rw [← PowerSeries.subst_exp_add h1 h2]
  congr 1
  abel

/-- The scalar twist as a Laurent series in `L⁻¹` over `H[z,z⁻¹]`. -/
def scalarDelSeries (e : R0) : LSer :=
  HahnSeries.ofPowerSeries ℤ R0 (scalarDel e)

/-- The scalar unit `u` as a Laurent series in `L⁻¹` over `H[z,z⁻¹]`. -/
def scalarUSeries (e : R0) : LSer :=
  HahnSeries.ofPowerSeries ℤ R0 (scalarU e)

theorem scalarUSeries_mul_scalarDelSeries (e : R0) :
    scalarUSeries e * scalarDelSeries e = scalarDelSeries 0 := by
  unfold scalarUSeries scalarDelSeries
  rw [← map_mul, scalarU_mul_scalarDel]

end HodgeAtoms
