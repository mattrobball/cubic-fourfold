module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section
open scoped BigOperators
namespace HodgeAtoms

/-- Iritani's shifted Fourier block is a unit, with its explicitly prescribed inverse.
Writing a negative natural exponent as the inverse of a positive power avoids any
coercion convention for subtraction in `Fin n`. The case of the blowup application,
`r ≥ 2`, `n = r - 1` and `ζ = exp (2πi / (r - 1))`, is the specialization obtained from
`Complex.isPrimitiveRoot_exp`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.fourier_block_invertibility"]
theorem fourier_block_invertibility {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    let F : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j l => (ζ ^ (j.val * (l.val + 1)))⁻¹
    let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j l => (n : ℂ)⁻¹ * ζ ^ (l.val * (j.val + 1))
    IsUnit F ∧ F⁻¹ = G := by
  dsimp only
  have hz : ζ ≠ 0 := (hζ.isUnit hn.ne').ne_zero
  have hnC : (n : ℂ) ≠ 0 := by simpa only [Nat.cast_ne_zero] using hn.ne'
  -- Orthogonality of the shifted root sums.
  have horth (j k : Fin n) :
      (∑ l : Fin n, (ζ ^ k.val / ζ ^ j.val) ^ (l.val + 1)) =
        if j = k then (n : ℂ) else 0 := by
    have hpow (i : Fin n) : (ζ ^ i.val) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm i.val n, pow_mul, hζ.pow_eq_one, one_pow]
    have hperiod : (ζ ^ k.val / ζ ^ j.val) ^ n = 1 := by
      rw [div_pow, hpow, hpow, div_self one_ne_zero]
    by_cases hjk : j = k
    · subst k
      simp [div_self (pow_ne_zero _ hz)]
    · have hne : ζ ^ k.val / ζ ^ j.val ≠ 1 := by
        intro heq
        have hp : ζ ^ k.val = ζ ^ j.val := (div_eq_one_iff_eq (pow_ne_zero _ hz)).mp heq
        exact hjk (Fin.ext (hζ.pow_inj k.isLt j.isLt hp).symm)
      have hsum : (∑ l : Fin n, (ζ ^ k.val / ζ ^ j.val) ^ l.val) = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne, hperiod, sub_self, zero_div]
      simp only [pow_succ, ← Finset.sum_mul, hsum, zero_mul, ite_eq_right hjk]
  -- The prescribed matrix is a right inverse.
  have h : (Matrix.of fun j l : Fin n => (ζ ^ (j.val * (l.val + 1)))⁻¹) *
      (Matrix.of fun j l : Fin n => (n : ℂ)⁻¹ * ζ ^ (l.val * (j.val + 1))) = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    have ht (l : Fin n) :
        (ζ ^ (j.val * (l.val + 1)))⁻¹ * ((n : ℂ)⁻¹ * ζ ^ (k.val * (l.val + 1))) =
          (n : ℂ)⁻¹ * (ζ ^ k.val / ζ ^ j.val) ^ (l.val + 1) := by
      simp only [pow_mul, div_eq_mul_inv]
      ring
    simp_rw [ht]
    rw [← Finset.mul_sum, horth j k]
    by_cases hjk : j = k
    · simp [hjk, hnC]
    · simp [hjk]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h),
    Matrix.inv_eq_right_inv h⟩

end HodgeAtoms
