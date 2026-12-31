module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient_public.fundamentalSolutionPolynomialCoefficient

@[expose] public noncomputable section

namespace HodgeAtoms

variable {A H D J I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [LinearOrder J]
    (pairing : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (bulkOdd : J → Bool)
    (correlator : D → ℕ → List H → Module.Dual A H)
    (basis : I → H) (basisOdd : I → Bool)


/-- The upper bound of a positive polynomial also bounds every coefficient
of its fundamental-solution image at infinity. -/
@[blueprint "fundamental_solution_polynomial_coefficient_above"]
theorem fundamentalSolutionPolynomialCoefficient_above (p : (I × ℕ) →₀ A)
    (d : D) (m : J →₀ ℕ) (i : ℤ) (hi : ∀ a ∈ p.support, (a.2 : ℤ) < i) :
    fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd p d m i = 0 := by
  classical
  unfold fundamentalSolutionPolynomialCoefficient Finsupp.sum
  exact Finset.sum_eq_zero fun a ha => if_neg (not_le_of_gt (hi a ha))

/-- At loop exponent `-j`, a polynomial supported on the zero loop level `(o, 0)` acts by the
level-`j` fundamental-solution coefficients in the directions `o`. -/
theorem fundamentalSolutionPolynomialCoefficient_mapDomain_zero (x : I →₀ A) (d : D)
    (m : J →₀ ℕ) (j : ℕ) :
    fundamentalSolutionPolynomialCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (x.mapDomain (fun o => (o, 0))) d m (-(j : ℤ)) =
      x.sum fun o c => c • genusZeroFundamentalSolution pairing bulk bulkOdd correlator
        (basis o) (basisOdd o) d m j := by
  classical
  unfold fundamentalSolutionPolynomialCoefficient
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun o _ => ?_
    simp
  · intro b
    simp
  · intro b c₁ c₂
    by_cases hb : (-(j : ℤ)) ≤ (b.2 : ℤ) <;> simp [hb, add_smul]

end HodgeAtoms
