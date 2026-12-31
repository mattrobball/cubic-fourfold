module

public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Algebra.Group.Action.Pi
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient.linear

public section

namespace HodgeAtoms

/-- The tangent coefficient of the fundamental solution is additive in the input. -/
theorem fundamentalSolutionTangentCoefficient_add {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p q : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (p + q) d m i =
      fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
          p d m i +
        fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
          q d m i := by
  by_cases hodd : ∀ j, bulkOdd j = true → m j ≤ 1
  · rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis basisOdd
        (p + q) d m i hodd,
      fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis basisOdd
        p d m i hodd,
      fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis basisOdd
        q d m i hodd]
    simp only [Pi.add_apply, fundamentalSolutionPolynomialCoefficient_add, smul_add,
      ← Finset.sum_add_distrib]
  · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
        correlator basis basisOdd (p + q) d m i hodd,
      fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
        correlator basis basisOdd p d m i hodd,
      fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
        correlator basis basisOdd q d m i hodd, add_zero]

/-- The tangent coefficient of the fundamental solution is linear over the coefficient ring
in the input. -/
theorem fundamentalSolutionTangentCoefficient_smul {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (c : A) (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) (i : ℤ) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (c • p) d m i =
      c • fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        p d m i := by
  by_cases hodd : ∀ j, bulkOdd j = true → m j ≤ 1
  · rw [fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis basisOdd
        (c • p) d m i hodd,
      fundamentalSolutionTangentCoefficient_eq_sum pairing bulk bulkOdd correlator basis basisOdd
        p d m i hodd]
    have hmap : ∀ x : (I × ℕ) →₀ A, x.mapRange (c * ·) (mul_zero c) = c • x := by
      intro x
      ext a
      simp [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
    simp only [Pi.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro _degrees _
    apply Finset.sum_congr rfl
    intro _powers _
    rw [← hmap, fundamentalSolutionPolynomialCoefficient_smul]
    exact smul_comm _ _ _
  · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
        correlator basis basisOdd (c • p) d m i hodd,
      fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree pairing bulk bulkOdd
        correlator basis basisOdd p d m i hodd, smul_zero]

/-- The tangent coefficient does not depend on the chosen antidiagonal finsets: two
`HasAntidiagonal` instances give the same coefficient, since both antidiagonals are the
pairs with the prescribed sum. -/
theorem fundamentalSolutionTangentCoefficient_antidiagonal_independent {A H D J I : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [AddMonoid D] [LinearOrder J]
    (i1 i2 : Finset.HasAntidiagonal D)
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) (i : ℤ) :
    @fundamentalSolutionTangentCoefficient A H D J I _ _ _ _ _ i1 _ pairing bulk bulkOdd
        correlator basis basisOdd p d m i =
      @fundamentalSolutionTangentCoefficient A H D J I _ _ _ _ _ i2 _ pairing bulk bulkOdd
        correlator basis basisOdd p d m i := by
  have hanti : ∀ e : D, @Finset.antidiagonal D _ i1 e = @Finset.antidiagonal D _ i2 e := by
    intro e
    ext ⟨x, y⟩
    constructor
    · intro h
      exact (@Finset.mem_antidiagonal _ _ i2 _ _).mpr ((@Finset.mem_antidiagonal _ _ i1 _ _).mp h)
    · intro h
      exact (@Finset.mem_antidiagonal _ _ i1 _ _).mpr ((@Finset.mem_antidiagonal _ _ i2 _ _).mp h)
  by_cases hodd : ∀ j, bulkOdd j = true → m j ≤ 1
  · rw [@fundamentalSolutionTangentCoefficient_eq_sum A H D J I _ _ _ _ _ i1 _ pairing bulk
        bulkOdd correlator basis basisOdd p d m i hodd,
      @fundamentalSolutionTangentCoefficient_eq_sum A H D J I _ _ _ _ _ i2 _ pairing bulk
        bulkOdd correlator basis basisOdd p d m i hodd, hanti]
  · rw [@fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree A H D J I _ _ _ _ _ i1 _
        pairing bulk bulkOdd correlator basis basisOdd p d m i hodd,
      @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree A H D J I _ _ _ _ _ i2 _
        pairing bulk bulkOdd correlator basis basisOdd p d m i hodd]

end HodgeAtoms
