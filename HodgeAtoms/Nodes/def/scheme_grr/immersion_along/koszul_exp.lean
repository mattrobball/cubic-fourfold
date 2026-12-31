module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.PowerSeries.Exp

public section

namespace HodgeAtoms.SchemeGRR

open PowerSeries

/-- The `p`-th coefficient of the product of the rescaled exponential factors
`1 - exp(-x_j X)` is `1 / p!` times the alternating sum of the `p`-th powers of the
partial sums of the `-x_j`. -/
theorem koszulExpCoeff (A : Type*) [CommRing A] [Algebra ℚ A] {r : ℕ} (x : Fin r → A) (p : ℕ) :
    coeff p (∏ j, (1 - rescale (-x j) (exp A))) =
      algebraMap ℚ A ((p.factorial : ℚ)⁻¹) *
        ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : A) ^ t.card * (∑ j ∈ t, -x j) ^ p := by
  have hprod : (∏ j, (1 - rescale (-x j) (exp A))) =
      ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset,
        (-1 : PowerSeries A) ^ t.card * ∏ j ∈ t, rescale (-x j) (exp A) := by
    rw [Finset.prod_sub (fun _ => (1 : PowerSeries A)) (fun j => rescale (-x j) (exp A))
      Finset.univ]
    simp
  have hrescale : ∀ t : Finset (Fin r),
      (∏ j ∈ t, rescale (-x j) (exp A)) = rescale (∑ j ∈ t, -x j) (exp A) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, rescale_zero, RingHom.comp_apply,
        constantCoeff_exp, map_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, exp_mul_exp_eq_exp_add]
  have hneg : ∀ n : ℕ, ((-1 : PowerSeries A) ^ n) = C ((-1 : A) ^ n) := by
    intro n
    have h1 : C (-1 : A) = -1 := by rw [map_neg, map_one]
    rw [← h1, ← map_pow]
  rw [hprod, map_sum (PowerSeries.coeff p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [hrescale, hneg, coeff_C_mul, coeff_rescale, coeff_exp, one_div]
  ring

end HodgeAtoms.SchemeGRR
