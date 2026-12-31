module

public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import all HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight

public section

namespace HodgeAtoms

/-- Unfold `FourierPositiveInputWeight` into its odd-exponent vanishing and total-degree
homogeneity conditions. -/
theorem fourierPositiveInputWeight_iff {D I J : Type} (curve : D → ℤ) (bulk : J → ℤ)
    (degree : I → ℕ) (w : ℤ) (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) :
    FourierPositiveInputWeight curve bulk degree w p ↔
      (∀ d m, (∃ j, Odd (bulk j) ∧ 1 < m j) → p d m = 0) ∧
      ∀ d m a z k, ((p d m (a, z)).coeff k) ≠ 0 →
        curve d + m.sum (fun j e => (e : ℤ) * bulk j) +
          degree a + 2 * (z : ℤ) + 2 * (k : ℤ) = w := by
  rfl

end HodgeAtoms
