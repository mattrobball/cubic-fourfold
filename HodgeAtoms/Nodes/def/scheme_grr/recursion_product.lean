module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.node_recursion
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import Mathlib.Tactic

public section

open PowerSeries Finset

namespace HodgeAtoms.SchemeGRR

/-- Two sequences with a logarithmic recursion have a convolution product with a logarithmic
recursion. -/
@[blueprint "scheme_grr.recursion_product"]
theorem recursion_product {R : Type*} [Ring R] [Algebra ℚ R] (A B α β : ℕ → R)
    (hA : ∀ k : ℕ, (k : ℚ) • A k = ∑ p ∈ antidiagonal k, α p.1 * A p.2)
    (hB : ∀ k : ℕ, (k : ℚ) • B k = ∑ p ∈ antidiagonal k, β p.1 * B p.2)
    (h : ∀ i j, Commute (β i) (A j)) (k : ℕ) :
    (k : ℚ) • ∑ p ∈ antidiagonal k, A p.1 * B p.2 =
      ∑ p ∈ antidiagonal k, (α p.1 + β p.1) * ∑ q ∈ antidiagonal p.2, A q.1 * B q.2 := by
  have h1 : PowerSeries.mk (fun k : ℕ => (k : ℚ) • A k) = PowerSeries.mk α * PowerSeries.mk A := by
    ext k; rw [coeff_mk, hA, coeff_mul]; simp only [coeff_mk]
  have h2 : PowerSeries.mk (fun k : ℕ => (k : ℚ) • B k) = PowerSeries.mk β * PowerSeries.mk B := by
    ext k; rw [coeff_mk, hB, coeff_mul]; simp only [coeff_mk]
  have h3 : PowerSeries.mk A * PowerSeries.mk β = PowerSeries.mk β * PowerSeries.mk A := by
    ext k
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine sum_congr rfl fun p _ => ?_
    simp only [coeff_mk, Prod.fst_swap, Prod.snd_swap]
    exact (h _ _).eq.symm
  have h4 : PowerSeries.mk (fun k : ℕ => (k : ℚ) • A k) * PowerSeries.mk B +
      PowerSeries.mk A * PowerSeries.mk (fun k : ℕ => (k : ℚ) • B k) =
      (PowerSeries.mk α + PowerSeries.mk β) * (PowerSeries.mk A * PowerSeries.mk B) := by
    rw [h1, h2, ← mul_assoc, h3, add_mul, mul_assoc, mul_assoc]
  have h5 := congrArg (coeff k) h4
  rw [map_add, coeff_mul, coeff_mul, coeff_mul, ← sum_add_distrib] at h5
  simp only [coeff_mk, coeff_mul, map_add] at h5
  rw [← h5, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← add_smul, ← Nat.cast_add, mem_antidiagonal.mp hp]

/-- The logarithmic derivative of the inverse Todd series. -/
@[blueprint "scheme_grr.todd_log_inverse"]
theorem inv_todd_mul_toddLog :
    (bernoulli'PowerSeries ℚ)⁻¹ * PowerSeries.mk (fun j => -toddLog j) =
      X * PowerSeries.derivative (bernoulli'PowerSeries ℚ)⁻¹ := by
  have h0 : constantCoeff (bernoulli'PowerSeries ℚ) ≠ 0 := by simp [bernoulli'PowerSeries]
  have h := todd_mul_toddLog
  have hi := PowerSeries.inv_mul_cancel _ h0
  have hn : PowerSeries.mk (fun j => -toddLog j) = -PowerSeries.mk toddLog := by ext; simp
  rw [hn, derivative_inv']
  linear_combination (-(bernoulli'PowerSeries ℚ)⁻¹ ^ 2) * h +
    (bernoulli'PowerSeries ℚ)⁻¹ * PowerSeries.mk toddLog * hi

/-- The logarithmic derivative of a power of the Todd series. -/
@[blueprint "scheme_grr.todd_log_power"]
theorem todd_pow_mul_toddLog (m : ℕ) :
    bernoulli'PowerSeries ℚ ^ m * PowerSeries.mk (fun j => (m : ℚ) * toddLog j) =
      X * PowerSeries.derivative (bernoulli'PowerSeries ℚ ^ m) := by
  have hn : PowerSeries.mk (fun j => (m : ℚ) * toddLog j) = C (m : ℚ) * PowerSeries.mk toddLog := by
    ext; simp
  rw [hn, Derivation.leibniz_pow]
  rcases m with _ | m
  · simp
  have h := todd_mul_toddLog
  rw [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_natCast]
  linear_combination (((m + 1 : ℕ) : PowerSeries ℚ) * bernoulli'PowerSeries ℚ ^ m) * h

/-- The coefficients of the inverse Todd series `(1 - e^{-t}) / t`. -/
@[blueprint "scheme_grr.todd_inverse_coeff"]
theorem coeff_inv_todd (j : ℕ) :
    coeff j (bernoulli'PowerSeries ℚ)⁻¹ = (-1) ^ j / (j + 1).factorial := by
  have h0 : constantCoeff (bernoulli'PowerSeries ℚ) ≠ 0 := by simp [bernoulli'PowerSeries]
  let E : PowerSeries ℚ := PowerSeries.mk fun j => (-1) ^ j / (j + 1).factorial
  have hE : 1 - rescale (-1 : ℚ) (exp ℚ) = X * E := by
    ext j
    rcases j with _ | j
    · simp
    · rw [coeff_succ_X_mul, coeff_mk, map_sub, coeff_one, coeff_rescale, coeff_exp]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, pow_succ,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring
  have h1 := TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg ℚ
  rw [hE] at h1
  have h2 : E * bernoulli'PowerSeries ℚ = 1 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    linear_combination h1
  rw [← (PowerSeries.eq_inv_iff_mul_eq_one h0).mpr h2, coeff_mk]

end HodgeAtoms.SchemeGRR
