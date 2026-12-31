module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Analysis.Complex.Basic
import TauCeti.RingTheory.PowerSeries.Order
import Mathlib.Algebra.BigOperators.Intervals

public noncomputable section

namespace HodgeAtoms

open PowerSeries

/-- Substitution of a single series with zero constant term preserves products
of scalar series even for a noncommutative coefficient algebra. -/
theorem baseOrigin_subst_mul {A : Type} [Ring A] [Algebra ℂ A]
    (U : PowerSeries A) (hU : constantCoeff U = 0) (f g : PowerSeries ℂ) :
    let ev (p : PowerSeries ℂ) := PowerSeries.mk fun k =>
      ∑ i ∈ Finset.range (k + 1), coeff i p • coeff k (U ^ i)
    ev f * ev g = ev (f * g) := by
  intro ev
  apply PowerSeries.ext
  intro k
  let trunc (p : PowerSeries ℂ) : PowerSeries A :=
    ∑ i ∈ Finset.range (k + 1), coeff i p • U ^ i
  have ht (p : PowerSeries ℂ) (n : ℕ) (hn : n ≤ k) :
      coeff n (ev p) = coeff n (trunc p) := by
    unfold ev trunc
    rw [coeff_mk, map_sum]
    simp only [coeff_smul]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_pow_eq_zero_of_lt hU (show n < i by omega), smul_zero]
  have hm : coeff k (ev f * ev g) = coeff k (trunc f * trunc g) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [ht f ij.1 (by omega), ht g ij.2 (by omega)]
  let term (i j : ℕ) := (coeff i f * coeff j g) • coeff k (U ^ (i + j))
  rw [hm]
  calc
    _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), term i j := by
      unfold trunc
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, coeff_smul]
    _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i), term i j := by
      refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj
      rw [Finset.mem_range] at hj
      unfold term
      rw [coeff_pow_eq_zero_of_lt hU (show k < i + j by omega), smul_zero]
    _ = _ := by
      rw [← Finset.sum_range_diag_flip (k + 1) term]
      unfold ev
      rw [coeff_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a f * coeff b g), Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      unfold term
      rw [show j + (i - j) = i by omega]

/-- The inverse exponential removes the primary column on the left.
This only uses the zero constant term of the exponent. -/
theorem baseOrigin_exp_inverse {A : Type} [Ring A] [Algebra ℂ A]
    (U E V : PowerSeries A) (hU : constantCoeff U = 0) :
    let expQ (u : PowerSeries A) := PowerSeries.mk fun k =>
      ∑ i ∈ Finset.range (k + 1), (i.factorial : ℂ)⁻¹ • coeff k (u ^ i)
    E = expQ U * V → V = expQ (-U) * E := by
  intro expQ hE
  let ev (p : PowerSeries ℂ) := PowerSeries.mk fun k =>
    ∑ i ∈ Finset.range (k + 1), coeff i p • coeff k (U ^ i)
  have he : expQ U = ev (exp ℂ) := by
    apply PowerSeries.ext
    intro k
    simp [expQ, ev, coeff_exp]
  have hn : expQ (-U) = ev (evalNegHom (exp ℂ)) := by
    apply PowerSeries.ext
    intro k
    unfold expQ ev evalNegHom
    rw [coeff_mk, coeff_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : (-U) ^ i = (-1 : ℂ) ^ i • (U ^ i) := by
      rw [← smul_pow, neg_one_smul]
    rw [hpow, coeff_smul, smul_smul, coeff_rescale, mul_comm]
    simp [coeff_exp]
  have ho : ev 1 = 1 := by
    apply PowerSeries.ext
    intro k
    unfold ev
    rw [coeff_mk, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i _ hi
      rw [coeff_one, ite_eq_right hi, zero_smul]
  have hmul : ev (evalNegHom (exp ℂ)) * ev (exp ℂ) = ev (evalNegHom (exp ℂ) * exp ℂ) :=
    baseOrigin_subst_mul U hU _ _
  rw [hE, ← mul_assoc, hn, he, hmul, mul_comm (evalNegHom _),
    exp_mul_exp_neg_eq_one, ho, one_mul]

end HodgeAtoms
