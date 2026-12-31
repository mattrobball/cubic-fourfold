module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.algebra
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.algebra

public noncomputable section

namespace HodgeAtoms

open scoped Classical in
/-- The value of `bulkDerivativeInput` at a curve class and a monomial. -/
theorem bulkDerivativeInput_apply {R₀ D J I : Type*} [CommRing R₀] [Algebra ℚ (Polynomial R₀)]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (theta : J → ℤ) (a : J)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial R₀)) (d : D) (m : J →₀ ℕ) :
    bulkDerivativeInput theta a q p d m =
      if ∃ j, Odd (theta j) ∧ 1 < m j then 0 else
      ((p d (m + Finsupp.single a 1)).mapDomain (fun u : I × ℕ => (u.1, u.2 + 1))).mapRange
        (fun c' => ((fourierLeftBulkCoefficient
          (fun j => if Odd (theta j) then (1 : ℤ) else 0) a m : ℤ) : Polynomial R₀) * c')
        (mul_zero _) +
      ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
        (((((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2 : ℤ) : Polynomial R₀) *
          ((bulkDerivSign theta a ns.1 : ℤ) : Polynomial R₀)) •
          ((p ds.1 ns.1).sum fun term c =>
            ((q term.1 ds.2 ns.2).mapRange (fun c' => c * c') (mul_zero c)).mapDomain
              (fun u : I × ℕ => (u.1, u.2 + term.2)))) := by
  unfold bulkDerivativeInput
  rfl

end HodgeAtoms
