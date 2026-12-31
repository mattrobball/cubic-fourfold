module

public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
import all HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Derivative

public section

/-- The `n`-th formal Gaussian stationary moment is the `2n`-th coefficient times `(2n-1)!!`. -/
theorem formalGaussianStationaryMoments_coeff {R : Type _} [Semiring R]
    (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (formalGaussianStationaryMoments f) =
      PowerSeries.coeff (2 * n) f * (Nat.doubleFactorial (2 * n - 1) : R) := by
  rw [formalGaussianStationaryMoments, PowerSeries.coeff_mk]

/-- The truncated moment sum of a polynomial may be computed over any longer range, as a sum of its even coefficients times double factorials. -/
theorem formalGaussianStationaryMoments_sum_eq {R : Type*} [CommRing R] (zz : R) (p : Polynomial R) (K : ℕ)
    (hK : p.natDegree / 2 + 1 ≤ K) :
    ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments (p : PowerSeries R)) * zz ^ n =
      ∑ n ∈ Finset.range K, p.coeff (2 * n) * (Nat.doubleFactorial (2 * n - 1) : R) * zz ^ n := by
  simp only [formalGaussianStationaryMoments_coeff, Polynomial.coeff_coe]
  refine Finset.sum_subset (Finset.range_subset_range.2 hK) fun n _ hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul]

/-- The truncated moment sum of a constant multiple of a polynomial is that constant times the moment sum. -/
theorem formalGaussianStationaryMoments_sum_smul {R : Type*} [CommRing R] (zz b : R) (p : Polynomial R) :
    ∑ n ∈ Finset.range ((Polynomial.C b * p).natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments ((Polynomial.C b * p : Polynomial R) : PowerSeries R)) *
          zz ^ n =
      b * ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
          PowerSeries.coeff n (formalGaussianStationaryMoments (p : PowerSeries R)) * zz ^ n := by
  have hle := Polynomial.natDegree_C_mul_le b p
  rw [formalGaussianStationaryMoments_sum_eq zz _ (p.natDegree / 2 + 1) (by omega), formalGaussianStationaryMoments_sum_eq zz p _ le_rfl,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul]
  ring

/-- Formal Gaussian integration by parts: the truncated moment sum of `X * p` is `z` times the
truncated moment sum of the derivative of `p`. -/
theorem formalGaussianStationaryMoments_sum_X_mul {R : Type*} [CommRing R] (zz : R)
    (p : Polynomial R) :
    ∑ n ∈ Finset.range ((Polynomial.X * p).natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments ((Polynomial.X * p : Polynomial R) : PowerSeries R)) *
          zz ^ n =
      zz * ∑ n ∈ Finset.range ((Polynomial.derivative p).natDegree / 2 + 1),
          PowerSeries.coeff n
            (formalGaussianStationaryMoments ((Polynomial.derivative p : Polynomial R) :
              PowerSeries R)) * zz ^ n := by
  have h1 : (Polynomial.X * p).natDegree ≤ p.natDegree + 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have := Polynomial.natDegree_X_le (R := R)
    omega
  have h2 := Polynomial.natDegree_derivative_le p
  have hdf : ∀ n : ℕ, ((2 * (n + 1) - 1).doubleFactorial : R) =
      ((2 * n + 1 : ℕ) : R) * ((2 * n - 1).doubleFactorial : R) := by
    intro n
    rcases n with _ | n
    · simp
    · rw [show 2 * (n + 1 + 1) - 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      push_cast
      ring
  rw [formalGaussianStationaryMoments_sum_eq zz _ (p.natDegree / 2 + 2) (by omega),
    formalGaussianStationaryMoments_sum_eq zz _ (p.natDegree / 2 + 2) (by omega),
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ]
  have hlast : p.coeff (2 * (p.natDegree / 2 + 1) + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Polynomial.coeff_derivative, hlast]
  simp only [mul_zero, zero_mul, add_zero, Polynomial.coeff_X_mul_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Polynomial.coeff_X_mul,
    Polynomial.coeff_derivative, show 2 * n + 1 + 1 - 1 = 2 * (n + 1) - 1 by omega, hdf]
  push_cast
  ring

/-- The truncated moment sum is additive in the polynomial. -/
theorem formalGaussianStationaryMoments_sum_add {R : Type*} [CommRing R] (zz : R) (p q : Polynomial R) :
    ∑ n ∈ Finset.range ((p + q).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments ((p + q : Polynomial R) : PowerSeries R)) *
          zz ^ n =
      ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
          PowerSeries.coeff n (formalGaussianStationaryMoments (p : PowerSeries R)) * zz ^ n +
        ∑ n ∈ Finset.range (q.natDegree / 2 + 1),
          PowerSeries.coeff n (formalGaussianStationaryMoments (q : PowerSeries R)) * zz ^ n := by
  have hpq := Polynomial.natDegree_add_le p q
  let K := max p.natDegree q.natDegree / 2 + 1
  rw [formalGaussianStationaryMoments_sum_eq zz (p + q) K (by omega), formalGaussianStationaryMoments_sum_eq zz p K (by omega),
    formalGaussianStationaryMoments_sum_eq zz q K (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add]
  ring

/-- The truncated moment sum respects subtraction. -/
theorem formalGaussianStationaryMoments_sum_sub {R : Type*} [CommRing R] (zz : R) (p q : Polynomial R) :
    ∑ n ∈ Finset.range ((p - q).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments (((p - q) : Polynomial R) : PowerSeries R)) * zz ^ n =
      (∑ n ∈ Finset.range ((p).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments (((p) : Polynomial R) : PowerSeries R)) * zz ^ n) - (∑ n ∈ Finset.range ((q).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments (((q) : Polynomial R) : PowerSeries R)) * zz ^ n) := by
  have h := formalGaussianStationaryMoments_sum_add zz (p - q) q
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Gaussian integration by parts in the form `M(X p - z p') = 0`. -/
theorem formalGaussianStationaryMoments_sum_ibp {R : Type*} [CommRing R] (zz : R) (p : Polynomial R) :
    ∑ n ∈ Finset.range ((Polynomial.X * p - Polynomial.C zz * Polynomial.derivative p).natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments (((Polynomial.X * p - Polynomial.C zz * Polynomial.derivative p) : Polynomial R) : PowerSeries R)) * zz ^ n = 0 := by
  rw [formalGaussianStationaryMoments_sum_sub, formalGaussianStationaryMoments_sum_X_mul,
    formalGaussianStationaryMoments_sum_smul, sub_self]

