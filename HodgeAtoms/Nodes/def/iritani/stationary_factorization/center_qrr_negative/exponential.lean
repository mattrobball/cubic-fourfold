module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Derivative
import Mathlib.Tactic

public section
namespace HodgeAtoms.QRR
open Polynomial

/-- Differentiating the finite exponential in a possibly noncommutative
algebra. Nilpotence kills the last term after differentiation. -/
theorem derivative_truncated_exp_of_central {H : Type} [Ring H] [Algebra ℂ H]
    (P : Polynomial H) (D : ℕ) (hnil : P^(D+1) = 0)
    (hc : ∀ j (x : H), Commute x (P.coeff j)) :
    let E := ∑ i ∈ Finset.range (D+1), ((i.factorial : ℂ)⁻¹) • P^i
    derivative E = E * derivative P := by
  intro E
  have comm : Commute (derivative P) P := by
    show derivative P * P = P * derivative P
    ext n
    rw [coeff_mul, coeff_mul]
    refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_swap
      (f := fun z => P.coeff z.1 * (derivative P).coeff z.2))
    refine Finset.sum_congr rfl fun z _ => (hc z.2 _).eq
  have hd (i : ℕ) : derivative (P^(i+1)) = (i+1) • (P^i * derivative P) := by
    rw [derivative_pow_eq_sum]
    have he (k : ℕ) (hk : k ∈ Finset.range (i+1)) :
        P^k * derivative P * P^(i+1-1-k) = P^i * derivative P := by
      rw [Finset.mem_range] at hk
      rw [mul_assoc, (comm.pow_right _).eq, ← mul_assoc, ← pow_add,
        show k + (i+1-1-k) = i by omega]
    rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range]
  have hlast : P^D * derivative P = 0 := by
    have he := hd D
    rw [hnil, map_zero, ← Nat.cast_smul_eq_nsmul ℂ] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero D)
  dsimp only [E]
  rw [map_sum, Finset.sum_range_succ', Finset.sum_mul, Finset.sum_range_succ]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, derivative_one,
    add_zero, smul_mul_assoc, hlast, smul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_smul, hd, ← Nat.cast_smul_eq_nsmul ℂ, Nat.factorial_succ,
    Nat.cast_mul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀
      (by exact_mod_cast Nat.succ_ne_zero i : ((i+1 : ℕ) : ℂ) ≠ 0), mul_one]

/-- Coefficients of the Euler derivative in a noncommutative polynomial ring. -/
theorem coeff_X_derivative_nsmul {H : Type} [Ring H] (P : Polynomial H) (n : ℕ) :
    (X * derivative P).coeff n = n • P.coeff n := by
  cases n with
  | zero => rw [coeff_X_mul_zero, zero_smul]
  | succ n => rw [coeff_X_mul, coeff_derivative, nsmul_eq_mul', Nat.cast_succ]

end HodgeAtoms.QRR
