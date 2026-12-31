module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

namespace HodgeAtoms
open BlowupCoefficientRings

/-- A homogeneous native coefficient has only one possible Laurent exponent.
Multiplying that exponent by the stride gives exactly the ramified coefficients. -/
theorem iritaniRamifiedMatrixEntry {d : ℤ} (hd : d < 0)
    {S : Type} [CommRing S] [Algebra ℂ S] {G : ℤ → Submodule ℂ S}
    (p : LaurentCompletionPresentation ℂ 2 d S G)
    (t : ℤ) (ht : t ≠ 0) (a b : ℤ) (c : ℤ → ℂ)
    (hc : ∀ k, c k ≠ 0 → 2 * k = a - b) (m : ℕ) (n : ℤ) :
    let k := a / 2 - b / 2
    p.coefficient m n (c k • p.polynomialMap (LaurentPolynomial.T (t * k))) =
      if m = 0 ∧ t ∣ n then c (n / t) else 0 := by
  intro k
  have he : p.coefficient m n (p.polynomialMap (LaurentPolynomial.T (t * k))) =
      if t * k = n then (if m = 0 then 1 else 0) else 0 := by
    rw [coefficient_polynomialMap hd,
      show (LaurentPolynomial.T (t * k) : LaurentPolynomial (Polynomial ℂ)) =
        LaurentPolynomial.C 1 * LaurentPolynomial.T (t * k) by simp,
      LaurentPolynomial.coeff_C_mul_T]
    split <;> simp [Polynomial.coeff_one]
  rw [map_smul, he, smul_eq_mul]
  by_cases hn : t * k = n
  · have hdiv : n / t = k := by rw [← hn, Int.mul_ediv_cancel_left _ ht]
    have htn : t ∣ n := ⟨k, hn.symm⟩
    by_cases hm : m = 0 <;> simp [hn, htn, hdiv, hm]
  · rw [ite_eq_right hn, mul_zero]
    symm
    split
    · next h =>
        by_contra hne
        have hdeg := hc _ hne
        have hk : k = n / t := by unfold k; omega
        exact hn ((congrArg (t * ·) hk).trans (Int.mul_ediv_cancel' h.2))
    · rfl

end HodgeAtoms
