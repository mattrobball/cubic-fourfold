module

public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient_public.fundamentalSolutionPolynomialCoefficient
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Finsupp.LSum

public section

namespace HodgeAtoms

variable {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)


/-- The polynomial coefficient is additive in the input polynomial. -/
theorem fundamentalSolutionPolynomialCoefficient_add (p q : (I × ℕ) →₀ A) (d : D) (m : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd (p + q) d m i =
      fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd p d m i +
      fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd q d m i := by
  classical
  unfold fundamentalSolutionPolynomialCoefficient
  rw [Finsupp.sum_add_index']
  · intro a
    split_ifs <;> simp
  · intro a b1 b2
    split_ifs <;> simp [add_smul]

/-- The polynomial coefficient is linear over the coefficient ring in the input polynomial. -/
theorem fundamentalSolutionPolynomialCoefficient_smul (c : A) (p : (I × ℕ) →₀ A) (d : D) (m : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (p.mapRange (c * ·) (mul_zero c)) d m i =
      c • fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd p d m i := by
  classical
  unfold fundamentalSolutionPolynomialCoefficient
  rw [Finsupp.sum_mapRange_index (fun a => by split_ifs <;> simp), Finsupp.smul_sum]
  apply Finsupp.sum_congr
  intro a _
  split_ifs <;> simp [mul_smul]

end HodgeAtoms
