module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials

public section

namespace HodgeAtoms

/-- Two signed series, each supported at monomials of one parity, commute up to the sign of their
parities. -/
theorem familyTwist_mul_eq_superSwapSign {J Lam B : Type} [LinearOrder J] [LinearOrder B]
    [AddCommGroup Lam]
    (degx : J → ℤ) (A : AddSubmonoid (Lam × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (θ : B → ℤ) (b b' : B) (f g : TwistSeries (familyTwist degx A hA))
    (hf : ∀ p, f.coeff p ≠ 0 → (Odd (θ b) ↔ Odd (p.2.sum fun j n => (n : ℤ) * degx j)))
    (hg : ∀ p, g.coeff p ≠ 0 → (Odd (θ b') ↔ Odd (p.2.sum fun j n => (n : ℤ) * degx j))) :
    f * g = superSwapSign θ b b' • (g * f) := by
  refine TwistSeries.mul_eq_smul_mul f g _ fun p q hp hq hgood => ?_
  rw [familyTwist_sgn, familyTwist_sgn, superSwapSign_def]
  refine neg_one_pow_bulkCrossExp_swap degx p.2 q.2 ?_
    ((hf p hp).trans (bulkOddExp_parity degx p.2)) ((hg q hq).trans (bulkOddExp_parity degx q.2))
  exact (familyTwist_good degx A hA (p + q)).mp hgood

end HodgeAtoms
