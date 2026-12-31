module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers

public section

namespace HodgeAtoms

/-- The coefficient of `z^j a^k` in the polynomial-map image of a Laurent polynomial is
its Laurent coefficient. -/
theorem coefficient_polynomialMap {degA : ℤ} (hdegA : degA < 0)
    {K0 : Type} [CommRing K0] [Algebra ℂ K0] {G : ℤ → Submodule ℂ K0}
    (p : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA K0 G)
    (q : LaurentPolynomial (Polynomial ℂ)) (j : ℕ) (k : ℤ) :
    p.coefficient j k (p.polynomialMap q) = ((q.coeff k).coeff j) := by
  have hCeq : ∀ (pp : Polynomial ℂ) (kk : ℤ),
      ((LaurentPolynomial.C pp).coeff kk) = if kk = 0 then pp else 0 := by
    intro pp kk
    have h1 : LaurentPolynomial.C pp =
        LaurentPolynomial.C pp * LaurentPolynomial.T 0 := by simp
    rw [h1, LaurentPolynomial.coeff_C_mul_T]
    by_cases hk : kk = 0
    · rw [ite_eq_left hk.symm, ite_eq_left hk]
    · rw [ite_eq_right (fun h => hk h.symm), ite_eq_right hk]
  have key : ∀ (qq : LaurentPolynomial (Polynomial ℂ)) (j : ℕ) (k : ℤ),
      p.coefficient j k (p.polynomialMap qq) = ((qq.coeff k).coeff j) := by
    intro qq
    induction qq using LaurentPolynomial.induction_on with
    | h_C a =>
        induction a using Polynomial.induction_on with
        | C c =>
            intro j k
            have hcc : LaurentPolynomial.C (Polynomial.C c) =
                algebraMap ℂ (LaurentPolynomial (Polynomial ℂ)) c := by
              rw [LaurentPolynomial.algebraMap_apply, Polynomial.algebraMap_apply]
              simp
            rw [hCeq]
            have hmap : p.polynomialMap (LaurentPolynomial.C (Polynomial.C c)) =
                algebraMap ℂ K0 c := by
              rw [hcc]
              exact AlgHom.commutes p.polynomialMap c
            rw [hmap, Algebra.algebraMap_eq_smul_one, map_smul, laurentCoefficient_one,
              smul_eq_mul]
            by_cases hk : k = 0 <;> by_cases hj : j = 0 <;>
              simp [hk, hj, Polynomial.coeff_C]
        | add pp qq hp hq =>
            intro j k
            simp only [map_add, LinearMap.map_add, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
        | monomial nn c ih =>
            intro j k
            have hfact : p.polynomialMap
                  (LaurentPolynomial.C (Polynomial.C c * Polynomial.X ^ (nn + 1))) =
                p.polynomialMap (LaurentPolynomial.C Polynomial.X) *
                  p.polynomialMap
                    (LaurentPolynomial.C (Polynomial.C c * Polynomial.X ^ nn)) := by
              have e : Polynomial.C c * Polynomial.X ^ (nn + 1) =
                  (Polynomial.C c * Polynomial.X ^ nn) * Polynomial.X := by ring
              rw [e, map_mul, map_mul, mul_comm]
            have eX : LaurentPolynomial.C Polynomial.X =
                LaurentPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 1) * LaurentPolynomial.T 0 := by simp
            rw [hfact, eX, coefficient_polynomialMap_monomial_mul_general hdegA p 1 0 j k _]
            by_cases hk : k = 0
            · by_cases hj : 1 ≤ j
              · rw [ite_eq_left hj]
                simp only [sub_zero]
                rw [ih (j - 1) k, hCeq, ite_eq_left hk, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow, hCeq, ite_eq_left hk, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow]
                by_cases hjn : j = nn + 1
                · have e1 : j - 1 = nn := by omega
                  simp [hjn, e1]
                · have e1 : j - 1 ≠ nn := by omega
                  simp [hjn, e1]
              · have hj0 : j = 0 := by omega
                subst hj0
                rw [ite_eq_right (by omega : ¬ (1 ≤ (0 : ℕ)))]
                subst hk
                rw [hCeq, ite_eq_left rfl]
                simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            · by_cases hj : 1 ≤ j
              · rw [ite_eq_left hj]
                simp only [sub_zero]
                rw [ih (j - 1) k, hCeq, ite_eq_right hk, hCeq, ite_eq_right hk]
                simp
              · rw [ite_eq_right hj, hCeq, ite_eq_right hk]
                simp
    | h_add hp hq =>
        intro j k
        simp only [map_add, LinearMap.map_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
    | h_C_mul_T nn a ih =>
        intro j k
        have hfact : p.polynomialMap
              (LaurentPolynomial.C a * LaurentPolynomial.T ((nn : ℤ) + 1)) =
            p.polynomialMap (LaurentPolynomial.T 1) *
              p.polynomialMap (LaurentPolynomial.C a * LaurentPolynomial.T (nn : ℤ)) := by
          have e : LaurentPolynomial.C a * LaurentPolynomial.T ((nn : ℤ) + 1) =
              (LaurentPolynomial.C a * LaurentPolynomial.T (nn : ℤ)) *
                LaurentPolynomial.T 1 := by
            rw [LaurentPolynomial.T_add, mul_assoc]
          rw [e, map_mul, mul_comm]
        have eT1 : LaurentPolynomial.T (1 : ℤ) =
            LaurentPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 0) * LaurentPolynomial.T 1 := by simp
        rw [hfact, eT1, coefficient_polynomialMap_monomial_mul_general hdegA p 0 1 j k _]
        simp only [Nat.sub_zero, Nat.zero_le, ↓reduceIte, sub_zero]
        rw [ih j (k - 1)]
        rw [LaurentPolynomial.coeff_C_mul_T, LaurentPolynomial.coeff_C_mul_T]
        by_cases hk : (nn : ℤ) + 1 = k
        · have e1 : (nn : ℤ) = k - 1 := by omega
          simp [hk, e1]
        · have e1 : (nn : ℤ) ≠ k - 1 := by omega
          simp [hk, e1]
    | h_C_mul_T_Z nn a ih =>
        intro j k
        have hfact : p.polynomialMap
              (LaurentPolynomial.C a * LaurentPolynomial.T (-(nn : ℤ) - 1)) =
            p.polynomialMap (LaurentPolynomial.T (-1)) *
              p.polynomialMap
                (LaurentPolynomial.C a * LaurentPolynomial.T (-(nn : ℤ))) := by
          have e : LaurentPolynomial.C a * LaurentPolynomial.T (-(nn : ℤ) - 1) =
              (LaurentPolynomial.C a * LaurentPolynomial.T (-(nn : ℤ))) *
                LaurentPolynomial.T (-1) := by
            have e2 : (-(nn : ℤ) - 1) = (-(nn : ℤ)) + (-1) := by ring
            rw [e2, LaurentPolynomial.T_add, mul_assoc]
          rw [e, map_mul, mul_comm]
        have eTm1 : LaurentPolynomial.T (-1 : ℤ) =
            LaurentPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ 0) * LaurentPolynomial.T (-1) := by simp
        rw [hfact, eTm1,
          coefficient_polynomialMap_monomial_mul_general hdegA p 0 (-1) j k _]
        simp only [Nat.sub_zero, Nat.zero_le, ↓reduceIte, sub_zero]
        have e3 : k - (-1) = k + 1 := by ring
        rw [e3, ih j (k + 1), LaurentPolynomial.coeff_C_mul_T, LaurentPolynomial.coeff_C_mul_T]
        by_cases hk : -(nn : ℤ) - 1 = k
        · have e1 : -(nn : ℤ) = k + 1 := by omega
          simp [hk, e1]
        · have e1 : -(nn : ℤ) ≠ k + 1 := by omega
          simp [hk, e1]
  exact key q j k

end HodgeAtoms
