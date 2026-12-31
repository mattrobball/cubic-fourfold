module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Rat

public section

namespace HodgeAtoms

/-- Rho-independence criterion for the formal Gaussian moment: if the coefficientwise
`rho`-derivative of a polynomial `P` in `u` over `Polynomial R` is
`derivative Q - u Q / z`, then the truncated Gaussian moment sum of `P` at `z` is a
constant polynomial in `rho`. -/
@[blueprint "stationary_gaussian_series_unit.rho_independence_criterion"]
theorem gaussianMoment_rhoIndependenceCriterion {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : Rˣ) (P Q : Polynomial (Polynomial R))
    (hPQ : ∀ i : ℕ, Polynomial.derivative (P.coeff i) =
      (Polynomial.derivative Q -
        Polynomial.C (Polynomial.C (((z⁻¹ : Rˣ) : R))) * (Polynomial.X * Q)).coeff i) :
    ∃ a : R, Polynomial.C a =
      ∑ n ∈ Finset.range (P.natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments
            ((P : Polynomial (Polynomial R)) : PowerSeries (Polynomial R))) *
          (Polynomial.C (z : R)) ^ n := by
  -- abbreviations: the scalar `z` in `Polynomial R` and the `u`-derivative expression
  set zz : Polynomial R := Polynomial.C (z : R) with hzzdef
  set zinvS : Polynomial R := Polynomial.C (((z⁻¹ : Rˣ) : R)) with hzinvdef
  set D : Polynomial (Polynomial R) :=
    Polynomial.derivative Q - Polynomial.C zinvS * (Polynomial.X * Q) with hDdef
  have hinv : zinvS * zz = 1 := by
    rw [hzinvdef, hzzdef, ← Polynomial.C_mul]
    have h1 : (((z⁻¹ : Rˣ) : R)) * (z : R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [h1, Polynomial.C_1]
  -- the Gaussian moment of `D` vanishes by integration by parts
  have hMD : ∑ n ∈ Finset.range (D.natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments
            ((D : Polynomial (Polynomial R)) : PowerSeries (Polynomial R))) * zz ^ n = 0 := by
    have hsub := formalGaussianStationaryMoments_sum_sub (R := Polynomial R) zz
      (Polynomial.derivative Q) (Polynomial.C zinvS * (Polynomial.X * Q))
    rw [hDdef]
    rw [hsub, formalGaussianStationaryMoments_sum_smul,
      formalGaussianStationaryMoments_sum_X_mul, ← mul_assoc, hinv, one_mul, sub_self]
  -- differentiating the moment sum of `P` gives the moment sum of `D`
  have hderiv : Polynomial.derivative
      (∑ n ∈ Finset.range (P.natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments
            ((P : Polynomial (Polynomial R)) : PowerSeries (Polynomial R))) * zz ^ n) = 0 := by
    set K := max P.natDegree D.natDegree / 2 + 1 with hKdef
    have hKP : P.natDegree / 2 + 1 ≤ K := by
      have hle := Nat.le_max_left P.natDegree D.natDegree
      omega
    have hKD : D.natDegree / 2 + 1 ≤ K := by
      have hle := Nat.le_max_right P.natDegree D.natDegree
      omega
    have hMP := formalGaussianStationaryMoments_sum_eq (R := Polynomial R) zz P K hKP
    have hMDK := formalGaussianStationaryMoments_sum_eq (R := Polynomial R) zz D K hKD
    rw [hMP, Polynomial.derivative_sum]
    have hterm : ∀ n : ℕ,
        Polynomial.derivative
            (P.coeff (2 * n) * ((Nat.doubleFactorial (2 * n - 1) : ℕ) : Polynomial R) * zz ^ n) =
          D.coeff (2 * n) * ((Nat.doubleFactorial (2 * n - 1) : ℕ) : Polynomial R) * zz ^ n := by
      intro n
      have hb : Polynomial.derivative
          (((Nat.doubleFactorial (2 * n - 1) : ℕ) : Polynomial R)) = 0 :=
        Polynomial.derivative_natCast
      have hc : Polynomial.derivative (zz ^ n) = 0 := by
        rw [Polynomial.derivative_pow, hzzdef, Polynomial.derivative_C]
        simp
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, hb, hc,
        ← hPQ (2 * n)]
      simp
    rw [Finset.sum_congr rfl (fun n _ => hterm n), ← hMDK]
    exact hMD
  -- a polynomial over a rational algebra with zero derivative is constant
  haveI : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  exact ⟨_, (Polynomial.eq_C_of_derivative_eq_zero hderiv).symm⟩

end HodgeAtoms
