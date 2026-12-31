module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_operator_gaussian.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import Mathlib.Tactic

public section
namespace HodgeAtoms

universe u

/-- In signed inverse degree the positive QRR exponent of a line with
Chern root minus e is the scalar Del exponent. -/
theorem qrrLineExponent_coeff {R : Type u} [CommRing R] [Algebra ℚ R]
    (a : ℤ) (ha : a = -1 ∨ a = 1) (e : LaurentPolynomial R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.rescale
        (algebraMap ℚ (LaurentPolynomial R) (a : ℚ)) (scalarDelExponent e)) =
      ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k+1),
        algebraMap ℚ (LaurentPolynomial R) (qrrCoeffRat a k lm.2 / (lm.1.factorial : ℚ)) *
          (-e) ^ lm.1 * LaurentPolynomial.T ((lm.2 : ℤ) - 1) := by
  let f := algebraMap ℚ (LaurentPolynomial R)
  rw [PowerSeries.coeff_rescale,scalarDelExponent_coeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l m => f (qrrCoeffRat a k m / (l.factorial : ℚ)) *
        (-e) ^ l * LaurentPolynomial.T ((m : ℤ) - 1))]
  have sign {S : Type u} [CommRing S] (i : ℚ →+* S) (x : S) (l : ℕ) :
      (-x) ^ l = i ((-1 : ℚ)^l) * x^l := by rw [map_pow, ← mul_pow, map_neg,map_one,neg_one_mul]
  by_cases hk : k = 0
  · rw [ite_eq_left hk,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro l hl
    have h := qrrLineExponent_scalar a ha k l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    rw [ite_eq_left hk] at h
    have he : (-e) ^ l = f ((-1 : ℚ)^l) * e^l := sign f e l
    rw [he, ← mul_assoc (f _) (f _), ← map_mul,h,map_zero,zero_mul,zero_mul]
  rw [ite_eq_right hk,Polynomial.bernoulli_def,map_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have h := qrrLineExponent_scalar a ha k l hle
  rw [ite_eq_right hk] at h
  have he : (-e) ^ l = f ((-1 : ℚ)^l) * e^l := sign f e l
  have hz : (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial R) *
      (LaurentPolynomial.T (-1)) ^ l = LaurentPolynomial.T (((k+1-l : ℕ) : ℤ) - 1) := by
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    congr 1
    omega
  rw [Polynomial.aeval_monomial, mul_pow, he, ← mul_assoc (f _) (f _), ← map_mul,h, ← hz]
  simp only [f,map_mul,map_pow]
  ring

end HodgeAtoms
