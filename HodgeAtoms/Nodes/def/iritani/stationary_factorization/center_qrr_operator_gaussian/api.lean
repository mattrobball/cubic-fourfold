module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_operator_gaussian
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_operator_gaussian

import Mathlib.Tactic
public section

namespace HodgeAtoms

/-- Defining equation of the symmetric-polynomial evaluation algebra homomorphism at `ch`. -/
theorem esymmEvalAlgHom_def (r : ℕ) (R : Type*) [CommRing R] (ch : Fin r → R) :
    esymmEvalAlgHom r R ch =
      (MvPolynomial.aeval ch).comp
        (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom := by
  rfl

/-- Defining equation of the negative QRR exponent power series in the Chern-class variables. -/
theorem qrrNegExpSeries_def (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (ch : Fin r → R) (z : Rˣ) :
    qrrNegExpSeries r R ch z =
      PowerSeries.mk fun k =>
        if k = 0 then 0 else
          - ∑ α : Option Unit,
              ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
                algebraMap ℚ R (qrrCoeffRat (qrrWeight α) k lm.2) *
                  (Option.elim α
                    (if lm.1 = 0 then (1 : R) else 0)
                    (fun _ => MvPolynomial.aeval ch
                      ((TauCeti.chernCharacterPolynomial r lm.1).map (algebraMap ℚ R)))) *
                  (((z ^ ((lm.2 : ℤ) - 1) : Rˣ)) : R) := by
  rfl

/-- The sign from the negative Chern root converts a one-line QRR summand
to the corresponding coefficient of the Bernoulli polynomial. -/
theorem qrrLineExponent_scalar (a : ℤ) (ha : a = -1 ∨ a = 1)
    (k l : ℕ) (hl : l ≤ k + 1) :
    qrrCoeffRat a k (k + 1 - l) / (l.factorial : ℚ) * (-1 : ℚ) ^ l =
      if k = 0 then 0 else
        (a : ℚ) ^ k * ((k : ℚ) * ((k+1 : ℕ) : ℚ))⁻¹ *
          (bernoulli (k + 1 - l) * ((k+1).choose l : ℚ)) := by
  rw [qrrCoeffRat]
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk,ite_eq_right hk,Nat.cast_choose (K := ℚ) hl]
  have hi : ((a : ℚ) ^ k)⁻¹ = (a : ℚ) ^ k := by
    rw [← inv_pow]
    rcases ha with h|h <;> simp [h]
  have hs : (-1 : ℚ) ^ k * (-1 : ℚ) ^ (k + 1 - l + 1) * (-1 : ℚ) ^ l = 1 := by
    rw [← pow_add, ← pow_add, show k + (k + 1 - l + 1) + l = 2 * (k+1) by omega,pow_mul]
    norm_num
  have hfac : ((k+1).factorial : ℚ) =
      ((k+1 : ℕ) : ℚ) * (k : ℚ) * ((k-1).factorial : ℚ) := by
    cases k with
    | zero => contradiction
    | succ k => rw [Nat.factorial_succ, Nat.factorial_succ, Nat.succ_sub_one]; push_cast; ring
  rw [hi,hfac]
  calc
    _ = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ (k + 1 - l + 1) * (-1 : ℚ) ^ l) *
        ((a : ℚ) ^ k * ((k-1).factorial : ℚ) * bernoulli (k + 1 - l) /
          ((l.factorial : ℚ) * ((k+1-l).factorial : ℚ))) := by ring
    _ = _ := by
      rw [hs,one_mul]
      have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
      have hk1 : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
      <;> ring

end HodgeAtoms
