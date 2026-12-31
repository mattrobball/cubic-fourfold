module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.exponential
import TauCeti.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

public section
namespace HodgeAtoms.QRR

/-- Transfer a logarithmic derivative identity from a commutative power
series ring to a polynomial over an arbitrary complex algebra. -/
theorem coeff_eq_of_log_derivative {A H : Type} [CommRing A] [Ring H] [Algebra ℂ H]
    (f : A →+* H) (z : ℂ) (C S : PowerSeries A)
    (hC : PowerSeries.X * PowerSeries.derivative C = C * S)
    (P E : Polynomial H) (hE : Polynomial.derivative E = E * Polynomial.derivative P)
    (h0 : E.coeff 0 = f (PowerSeries.coeff 0 C))
    (hP : ∀ n : ℕ, n • P.coeff n = z^n • f (PowerSeries.coeff n S)) (n : ℕ) :
    E.coeff n = z^n • f (PowerSeries.coeff n C) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, pow_zero, one_smul, h0]
    apply smul_right_injective H (by exact_mod_cast hn : (n : ℂ) ≠ 0)
    dsimp only
    have hc := congrArg (PowerSeries.coeff n) hC
    rw [PowerSeries.coeff_X_mul_derivative, PowerSeries.coeff_mul, ← nsmul_eq_mul] at hc
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_comm n, ← map_nsmul f,
      hc, map_sum, Finset.smul_sum, ← coeff_X_derivative_nsmul E n, hE, ← mul_assoc,
      Polynomial.X_mul, mul_assoc, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : j.1 + j.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    rw [coeff_X_derivative_nsmul, map_mul, ← he, pow_add, mul_smul, ← mul_smul_comm (z^j.2), ← hP j.2]
    by_cases h : j.2 = 0
    · simp [h]
    rw [ih j.1 (by omega), smul_mul_assoc]

/-- Newton's identity determines the rescaled Chern coefficients from
a nilpotent central logarithm in the target algebra. -/
theorem exp_coeff_eq_chernSeries {H : Type} [Ring H] [Algebra ℂ H]
    {r : ℕ} (f : MvPolynomial (Fin r) ℂ →ₐ[ℂ] H) (z : ℂ)
    (P : Polynomial H) (D : ℕ) (hnil : P^(D+1) = 0)
    (hc : ∀ j (x : H), Commute x (P.coeff j)) (h0 : P.coeff 0 = 0)
    (hP : ∀ n : ℕ, n ≠ 0 → n • P.coeff n =
      z^n • f ((-1)^(n+1) * TauCeti.newtonMvPolynomial ℂ r n)) (n : ℕ) :
    (∑ i ∈ Finset.range (D+1), ((i.factorial : ℂ)⁻¹) • P^i).coeff n =
      z^n • f (PowerSeries.coeff n (TauCeti.chernSeries (MvPolynomial.X :
        Fin r → MvPolynomial (Fin r) ℂ))) := by
  refine coeff_eq_of_log_derivative f.toRingHom z _ _
    (TauCeti.X_mul_derivative_chernSeries ℂ (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℂ))
    P _ (derivative_truncated_exp_of_central P D hnil hc) ?_ ?_ n
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [TauCeti.coeff_chernSeries]
    intro i _ hi
    rw [AddMonoidAlgebra.coeff_smul_apply, ← Polynomial.constantCoeff_apply, map_pow,
      Polynomial.constantCoeff_apply, h0, zero_pow hi, smul_zero]
  · intro k
    rw [PowerSeries.coeff_mk, MvPolynomial.aeval_X_left]
    by_cases hk : k = 0
    · simp [hk]
    rw [ite_eq_right hk]
    exact hP k hk

end HodgeAtoms.QRR
