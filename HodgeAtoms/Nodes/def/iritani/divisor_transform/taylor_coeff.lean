module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.NatInt
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- Taking the coefficient of the Taylor recurrence turns it into the ordinary
recurrence for the loop coefficients. -/
@[blueprint "HodgeAtoms.divisorTaylorFamily_coeff"]
theorem divisorTaylorFamily_coeff {H : Type*} [Ring H] [Algebra ℂ H]
    (W : ℕ → ℕ → LaurentPolynomial H) (i m B : ℕ)
    (hW : ((m + 1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1 *
        W i (m + 1) =
      ∑ k ∈ Finset.range (B + 1), if 2 ≤ k then
        (((i + k).choose k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T k *
          W (i + k) m else 0) :
    ∀ z : ℤ, ((m : ℂ) + 1) • (W i (m + 1)).coeff (z - 1) =
      ∑ k ∈ Finset.Icc 2 B,
        (((i + k).choose k : ℕ) : ℂ) • (W (i + k) m).coeff (z - k) := by
  intro z
  have hsmul : ∀ (n : ℕ) (x : H), (n : ℂ) • x = (n : H) * x := by
    intro n x
    calc (n : ℂ) • x = n • x := Nat.cast_smul_eq_nsmul ℂ n x
      _ = (n : H) * x := nsmul_eq_mul n x
  have hcoefC : ∀ x : H, ((m : ℂ) + 1) • x = ((m + 1 : ℕ) : H) * x := by
    intro x
    have hcast : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    exact hsmul (m + 1) x
  have hL :
      ((((m + 1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1 *
          W i (m + 1)).coeff z) =
        ((m + 1 : ℕ) : H) * (W i (m + 1)).coeff (z - 1) := by
    rw [mul_assoc, AddMonoidAlgebra.coeff_natCast_mul, LaurentPolynomial.T_mul,
      LaurentPolynomial.coeff_mul_T]
  have hR :
      (∑ k ∈ Finset.range (B + 1), if 2 ≤ k then
        (((i + k).choose k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T k *
          W (i + k) m else 0).coeff z =
      ∑ k ∈ Finset.range (B + 1), if 2 ≤ k then
        (((i + k).choose k : ℕ) : H) * (W (i + k) m).coeff (z - k) else 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h2 : 2 ≤ k
    · rw [ite_eq_left h2, ite_eq_left h2, mul_assoc, AddMonoidAlgebra.coeff_natCast_mul,
        LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T]
    · rw [ite_eq_right h2, ite_eq_right h2]
      simp
  have hcoef :
      (((m + 1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1 *
          W i (m + 1)).coeff z =
      ∑ k ∈ Finset.range (B + 1), if 2 ≤ k then
        (((i + k).choose k : ℕ) : H) * (W (i + k) m).coeff (z - k) else 0 := by
    have h := congrArg (fun f : LaurentPolynomial H => f.coeff z) hW
    rw [hR] at h
    exact h
  have hsum :
      (∑ k ∈ Finset.range (B + 1), if 2 ≤ k then
        (((i + k).choose k : ℕ) : H) * (W (i + k) m).coeff (z - k) else 0) =
      ∑ k ∈ Finset.Icc 2 B,
        (((i + k).choose k : ℕ) : ℂ) • (W (i + k) m).coeff (z - k) := by
    have hf : (Finset.range (B + 1)).filter (fun k : ℕ => 2 ≤ k) =
        Finset.Icc 2 B := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← hf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h2 : 2 ≤ k
    · rw [ite_eq_left h2, ite_eq_left h2]
      exact (hsmul ((i + k).choose k) ((W (i + k) m).coeff (z - k))).symm
    · rw [ite_eq_right h2, ite_eq_right h2]
  calc
    ((m : ℂ) + 1) • (W i (m + 1)).coeff (z - 1)
        = ((m + 1 : ℕ) : H) * (W i (m + 1)).coeff (z - 1) := hcoefC _
    _ = (((m + 1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1 *
          W i (m + 1)).coeff z := hL.symm
    _ = ∑ k ∈ Finset.range (B + 1), if 2 ≤ k then
          (((i + k).choose k : ℕ) : H) * (W (i + k) m).coeff (z - k) else 0 := hcoef
    _ = ∑ k ∈ Finset.Icc 2 B,
          (((i + k).choose k : ℕ) : ℂ) • (W (i + k) m).coeff (z - k) := hsum

end HodgeAtoms
