module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

open scoped BigOperators

namespace HodgeAtoms

/-- The boundary coefficient of a product with a constant monomial times `X ^ u`: the double
coefficient at outer degree `r` and inner degree `p` is a double convolution sum in the
`u ≤ r` and `v ≤ p` range, and zero otherwise. -/
theorem qrrFlowGRRBoundaryCoeff
    (A B : Polynomial (Polynomial ℂ)) (c : ℂ) (u v r p : ℕ) :
    ((A * (Polynomial.C (Polynomial.monomial v c) * Polynomial.X ^ u * B)).coeff r).coeff p =
      if u ≤ r ∧ v ≤ p then
        c * ∑ i ∈ Finset.range (r - u + 1), ∑ h ∈ Finset.range (p - v + 1),
          ((A.coeff i).coeff h) * ((B.coeff (r - u - i)).coeff (p - v - h))
      else 0 := by
  have hE : A * (Polynomial.C (Polynomial.monomial v c) * Polynomial.X ^ u * B)
      = Polynomial.C (Polynomial.monomial v c) * ((A * B) * Polynomial.X ^ u) := by
    ring
  have hQ (n : ℕ) :
      (A * B).coeff n =
        ∑ i ∈ Finset.range (n + 1), (A.coeff i) * (B.coeff (n - i)) := by
    rw [Polynomial.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (A.coeff i) * (B.coeff j)) n
  have hInner (n m : ℕ) :
      (((A * B).coeff n).coeff m) =
        ∑ i ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (m + 1),
          ((A.coeff i).coeff h) * ((B.coeff (n - i)).coeff (m - h)) := by
    rw [hQ n, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun h k => ((A.coeff i).coeff h) * ((B.coeff (n - i)).coeff k)) m
  rw [hE, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  rw [← Polynomial.C_mul_X_pow_eq_monomial (a := c) (n := v)]
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hu : u ≤ r
  · by_cases hv : v ≤ p
    · rw [ite_eq_left hv, ite_eq_left hu, hInner (r - u) (p - v),
        ite_eq_left ⟨hu, hv⟩]
    · rw [ite_eq_right hv, ite_eq_right (fun h : u ≤ r ∧ v ≤ p => hv h.2), mul_zero]
  · rw [ite_eq_right hu, ite_eq_right (fun h : u ≤ r ∧ v ≤ p => hu h.1)]
    by_cases hv : v ≤ p
    · rw [ite_eq_left hv, Polynomial.coeff_zero, mul_zero]
    · rw [ite_eq_right hv, mul_zero]

end HodgeAtoms
