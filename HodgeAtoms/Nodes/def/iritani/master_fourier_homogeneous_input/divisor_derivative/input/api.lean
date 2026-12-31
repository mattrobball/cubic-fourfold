module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.input
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.input

public section

namespace HodgeAtoms

open scoped Classical in
/-- The value of `divisorDerivativeInput` at a curve class and a monomial. -/
theorem divisorDerivativeInput_apply {A D J I : Type*} [CommRing A]
    [AddMonoid D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (theta : J → ℤ) (c : D → A)
    (q : I → D → (J →₀ ℕ) → ((I × ℕ) →₀ A))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : D) (m : J →₀ ℕ) :
    divisorDerivativeInput theta c q p d m =
      if ∃ j, Odd (theta j) ∧ 1 < m j then 0 else
      c d • (p d m).mapDomain (fun u : I × ℕ => (u.1, u.2 + 1)) +
      ∑ ds ∈ Finset.antidiagonal d, ∑ ns ∈ Finset.antidiagonal m,
        ((-1 : ℤ) ^ bulkCrossExp theta ns.1 ns.2) •
          (p ds.1 ns.1).sum fun term a =>
            (a • q term.1 ds.2 ns.2).mapDomain (fun u : I × ℕ => (u.1, u.2 + term.2)) := by
  unfold divisorDerivativeInput
  rfl

end HodgeAtoms
