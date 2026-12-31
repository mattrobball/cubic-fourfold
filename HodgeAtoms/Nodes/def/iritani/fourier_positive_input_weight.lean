module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Complex.Basic

public section

namespace HodgeAtoms

/-- The total degree of a polynomial positive loop in an equivariant frame,
counting the numerical monomial, bulk degree, basis, z and λ. -/
@[blueprint "fourier_positive_input_weight"]
def FourierPositiveInputWeight {D I J : Type} (curve : D → ℤ) (bulk : J → ℤ)
    (degree : I → ℕ) (w : ℤ) (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) : Prop :=
  (∀ d m, (∃ j, Odd (bulk j) ∧ 1 < m j) → p d m = 0) ∧
  ∀ d m a z k, ((p d m (a,z)).coeff k) ≠ 0 →
    curve d + m.sum (fun j e => (e : ℤ) * bulk j) +
      degree a + 2 * (z : ℤ) + 2 * (k : ℤ) = w

end HodgeAtoms
