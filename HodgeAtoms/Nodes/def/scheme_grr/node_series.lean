module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

public section

open PowerSeries Finset

namespace HodgeAtoms.SchemeGRR

/-- The coefficient of degree `k` of the correction which a node with branch classes `a` and `b`
makes to the Todd class: `B_k / k! * Σ_{i + j = k - 2} (-1)^i a^i b^j`, and zero for `k < 2`. -/
@[blueprint "scheme_grr.node_coeff"]
noncomputable def nodeCoeff {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | k + 2 => (bernoulli (k + 2) / (k + 2).factorial : ℚ) •
      ∑ i ∈ range (k + 1), (-1 : R) ^ i * (a ^ i * b ^ (k - i))

theorem nodeCoeff_zero {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) : nodeCoeff a b 0 = 0 := by
  rw [nodeCoeff]

theorem nodeCoeff_one {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) : nodeCoeff a b 1 = 0 := by
  rw [nodeCoeff]

theorem nodeCoeff_add_two {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) (k : ℕ) :
    nodeCoeff a b (k + 2) = (bernoulli (k + 2) / (k + 2).factorial : ℚ) •
      ∑ i ∈ range (k + 1), (-1 : R) ^ i * (a ^ i * b ^ (k - i)) := by
  rw [nodeCoeff]

theorem map_nodeCoeff {R S : Type*} [Ring R] [Algebra ℚ R] [Ring S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (a b : R) (k : ℕ) : φ (nodeCoeff a b k) = nodeCoeff (φ a) (φ b) k := by
  match k with
  | 0 => rw [nodeCoeff_zero, nodeCoeff_zero, map_zero]
  | 1 => rw [nodeCoeff_one, nodeCoeff_one, map_zero]
  | k + 2 => simp [nodeCoeff_add_two, map_sum]

/-- The Todd coefficients of the sum of the two branch classes and the node correction:
`(a + b) a b h_k = f_k (b a^k + a b^k)` in degree `k ≥ 2`. -/
theorem add_mul_nodeCoeff {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) (k : ℕ) (hk : 2 ≤ k) :
    (a + b) * (a * b * nodeCoeff a b k) =
      (bernoulli' k / k.factorial : ℚ) • (b * a ^ k + a * b ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [nodeCoeff_add_two]
  by_cases ho : Odd (k + 2)
  · have h1 : bernoulli (k + 2) = 0 := bernoulli_eq_zero_of_odd ho (by omega)
    have h2 : bernoulli' (k + 2) = 0 := bernoulli'_eq_zero_of_odd ho (by omega)
    simp [h1, h2]
  · have he : Even k := by
      rcases Nat.even_or_odd k with h | h
      · exact h
      · exact absurd (by obtain ⟨m, rfl⟩ := h; exact ⟨m + 1, by ring⟩) ho
    rw [bernoulli'_eq_bernoulli, (he.add (by decide : Even 2)).neg_one_pow, one_mul]
    rw [mul_smul_comm, mul_smul_comm]
    congr 1
    have hg : (a + b) * ∑ i ∈ range (k + 1), (-1 : R) ^ i * (a ^ i * b ^ (k - i)) =
        a ^ (k + 1) + b ^ (k + 1) := by
      have h := (Commute.all (-a) b).geom_sum₂_mul (k + 1)
      have hodd : Odd (k + 1) := he.add_one
      rw [hodd.neg_pow] at h
      have hs : ∑ i ∈ range (k + 1), (-1 : R) ^ i * (a ^ i * b ^ (k - i)) =
          ∑ i ∈ range (k + 1), (-a) ^ i * b ^ (k + 1 - 1 - i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [neg_pow a, mul_assoc, Nat.add_sub_cancel]
      rw [hs]
      linear_combination -h
    linear_combination a * b * hg

end HodgeAtoms.SchemeGRR
