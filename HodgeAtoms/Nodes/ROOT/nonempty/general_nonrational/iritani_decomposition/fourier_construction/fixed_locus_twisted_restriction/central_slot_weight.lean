module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_chern_polynomial
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public section
namespace HodgeAtoms
open Polynomial
local notation "Laur" => LaurentPolynomial ℂ

/-- A test intertwining the polynomial variable with the Laurent generator
evaluates an Euler factor by a weighted sum of its Chern tests. -/
theorem bigJFixed_central_slot_weight {R A : Type} [Ring R] [Ring A] [Algebra ℂ R]
    (f : R →+* A) (test : Polynomial A →+ Laur)
    (hx : ∀ p, test (p * X) = LaurentPolynomial.T 1 * test p)
    (a : ℤ) (r : ℕ) (c : ℕ → R) (w : Polynomial A) :
    test (w * (∑ i ∈ Finset.range (r + 1),
      C ((a : ℂ) ^ (r-i) • c i) * X ^ (r-i)).map f) =
    ∑ i ∈ Finset.range (r + 1),
      (LaurentPolynomial.C (a : ℂ) * LaurentPolynomial.T 1) ^ (r-i) *
        test (w * C (f (c i))) := by
  have hpow (p : Polynomial A) (n : ℕ) :
      test (p * X ^ n) = LaurentPolynomial.T 1 ^ n * test p := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, hx, ih, ← mul_assoc, ← pow_succ']
  rw [Polynomial.map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← mul_assoc,
    hpow, ← Int.cast_pow, Int.cast_smul_eq_zsmul, map_zsmul, map_zsmul, mul_smul_comm,
    map_zsmul, zsmul_eq_mul, Int.cast_pow, mul_pow, map_intCast]
  ac_rfl

end HodgeAtoms
