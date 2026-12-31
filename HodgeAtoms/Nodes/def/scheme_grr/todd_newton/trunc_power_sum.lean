module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
public import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.PowerSumPolynomials
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

public section

namespace HodgeAtoms.SchemeGRR

/-- Truncating the universal power-sum polynomial `P_j` to the first `r` Chern variables
(setting `c_i = 0` for `i > r`) gives the Newton polynomial in `r` variables, in positive
degree. -/
theorem truncPowerSumPolynomial_eq_newtonMvPolynomial {r j : ℕ} (hj : 0 < j) :
    MvPolynomial.aeval
      (fun i : ℕ+ => if h : (i : ℕ) ≤ r then
        (MvPolynomial.X ⟨(i : ℕ) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos one_pos) h⟩ :
          MvPolynomial (Fin r) ℤ) else 0)
      (Stacks.AlgebraicGeometry.powerSumPolynomial j : MvPolynomial ℕ+ ℤ) =
    TauCeti.newtonMvPolynomial ℤ r j := by
  classical
  set φ : ℕ+ → MvPolynomial (Fin r) ℤ := fun i : ℕ+ => if h : (i : ℕ) ≤ r then
    (MvPolynomial.X ⟨(i : ℕ) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt i.pos one_pos) h⟩ :
      MvPolynomial (Fin r) ℤ) else 0 with hφdef
  have hesymm_succ : ∀ t : ℕ,
      MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) ℤ (i.val + 1))
        (φ (Nat.succPNat t)) = MvPolynomial.esymm (Fin r) ℤ (t + 1) := by
    intro t
    by_cases ht : t + 1 ≤ r
    · have hφt : φ (Nat.succPNat t) =
          (MvPolynomial.X ⟨t, by omega⟩ : MvPolynomial (Fin r) ℤ) := by
        simp only [hφdef]
        split_ifs with h
        · congr 2
        · exfalso
          exact h ht
      rw [hφt, MvPolynomial.aeval_X]
    · have hφt : φ (Nat.succPNat t) = 0 := by
        rw [hφdef]
        simp only [Nat.succPNat_coe]
        exact dite_eq_right ht
      rw [hφt, map_zero, MvPolynomial.esymm,
        Finset.powersetCard_eq_empty.2 (by simp; omega), Finset.sum_empty]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
    have hrec : TauCeti.newtonMvPolynomial ℤ r (p + 1) =
        ∑ t ∈ Finset.range p, MvPolynomial.C ((-1 : ℤ) ^ t) * φ (Nat.succPNat t) *
          TauCeti.newtonMvPolynomial ℤ r (p - t) +
        MvPolynomial.C ((-1 : ℤ) ^ p * (↑p + 1)) * φ (Nat.succPNat p) := by
      refine (TauCeti.eq_newtonMvPolynomial_iff.2 ?_).symm
      rw [map_add, map_sum]
      have hterm : ∀ t ∈ Finset.range p,
          MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) ℤ (i.val + 1))
            (MvPolynomial.C ((-1 : ℤ) ^ t) * φ (Nat.succPNat t) *
              TauCeti.newtonMvPolynomial ℤ r (p - t)) =
          MvPolynomial.C ((-1 : ℤ) ^ t) * MvPolynomial.esymm (Fin r) ℤ (t + 1) *
            MvPolynomial.psum (Fin r) ℤ (p - t) := by
        intro t _
        rw [map_mul, map_mul, MvPolynomial.aeval_C, hesymm_succ t,
          TauCeti.aeval_esymm_newtonMvPolynomial, ← MvPolynomial.C_eq_algebraMap]
      rw [Finset.sum_congr rfl hterm, map_mul, MvPolynomial.aeval_C, hesymm_succ p,
        MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin r) ℤ (p + 1) (Nat.succ_pos p)]
      have hsum : (∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + 1) with
            a.1 ∈ Set.Ioo 0 (p + 1),
            (-1) ^ a.1 * MvPolynomial.esymm (Fin r) ℤ a.1 * MvPolynomial.psum (Fin r) ℤ a.2) =
          -∑ t ∈ Finset.range p, MvPolynomial.C ((-1 : ℤ) ^ t) *
            MvPolynomial.esymm (Fin r) ℤ (t + 1) * MvPolynomial.psum (Fin r) ℤ (p - t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun a _ => a.1 - 1) ?_ ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
          obtain ⟨hadd, hlo, hhi⟩ := ha
          rw [Finset.mem_range]
          omega
        · intro a₁ ha₁ a₂ ha₂ h
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha₁ ha₂
          obtain ⟨hadd₁, hlo₁, -⟩ := ha₁
          obtain ⟨hadd₂, hlo₂, -⟩ := ha₂
          have e1 : a₁.1 = a₂.1 := by omega
          have e2 : a₁.2 = a₂.2 := by omega
          exact Prod.ext e1 e2
        · intro t ht
          rw [Finset.mem_range] at ht
          refine ⟨(t + 1, p - t), ?_, by simp⟩
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          refine ⟨by omega, by simp, by omega⟩
        · intro a ha
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
          obtain ⟨hadd, hlo, hhi⟩ := ha
          obtain ⟨t, ht⟩ : ∃ t, a.1 = t + 1 := ⟨a.1 - 1, by omega⟩
          have ht2 : a.2 = p - t := by omega
          rw [ht, ht2]
          simp only [Nat.add_sub_cancel]
          rw [pow_succ]
          simp only [map_pow, map_neg, map_one]
          ring
      rw [hsum]
      have hsign : (-1 : MvPolynomial (Fin r) ℤ) ^ (p + 1 + 1) = (-1) ^ p := by
        have e : p + 1 + 1 = p + 2 := by omega
        rw [e, pow_add]
        simp [pow_two]
      rw [hsign]
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_one,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [hrec, Stacks.AlgebraicGeometry.coe_powerSumPolynomial_succ p, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [map_mul, map_mul, MvPolynomial.aeval_C, ih (p - t) (by omega) (by omega),
        MvPolynomial.aeval_X, ← MvPolynomial.C_eq_algebraMap]
    · rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        ← MvPolynomial.C_eq_algebraMap]

end HodgeAtoms.SchemeGRR
