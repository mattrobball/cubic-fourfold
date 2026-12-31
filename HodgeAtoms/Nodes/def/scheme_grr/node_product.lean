module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.node_series
public import Mathlib.NumberTheory.BernoulliPolynomials
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

public section

open PowerSeries Finset

namespace HodgeAtoms.SchemeGRR

/-- The Todd series evaluated at `a t` and `b t`, with the branch sum and node correction:
`(a + b) (1 + a b h) = b f(a) + a f(b) - a b t`. -/
theorem add_mul_node_series {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) :
    C (a + b) * (1 + C (a * b) * PowerSeries.mk (nodeCoeff a b)) =
      C b * rescale a (bernoulli'PowerSeries R) + C a * rescale b (bernoulli'PowerSeries R) -
        C (a * b) * X := by
  ext k
  have hB : ∀ (x : R) (k : ℕ), coeff k (rescale x (bernoulli'PowerSeries R)) =
      x ^ k * algebraMap ℚ R (bernoulli' k / k.factorial) := fun x k => by
    rw [coeff_rescale, bernoulli'PowerSeries, coeff_mk]
  rw [coeff_C_mul, map_add, coeff_C_mul, coeff_mk, map_sub, map_add, coeff_C_mul, coeff_C_mul,
    hB, hB, coeff_C_mul]
  match k with
  | 0 => simp [nodeCoeff_zero]; ring
  | 1 =>
    have h2 : algebraMap ℚ R 2⁻¹ * 2 = 1 := by
      rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
    simp only [nodeCoeff_one, bernoulli'_one, coeff_one, coeff_X, Nat.factorial_one, Nat.cast_one,
      div_one, one_div, one_ne_zero, ite_true, ite_false, pow_one, mul_zero, add_zero, mul_one]
    linear_combination (-(a * b)) * h2
  | k + 2 =>
    have h := add_mul_nodeCoeff a b (k + 2) (by omega)
    rw [Algebra.smul_def] at h
    simp only [coeff_one, coeff_X, Nat.add_eq_zero_iff, ite_false, Nat.reduceEqDiff,
      OfNat.ofNat_ne_zero, and_false, mul_zero, sub_zero, zero_add]
    rw [h]
    ring

/-- The node identity for the Todd series: `f(a) f(b) = f(a + b) (1 + a b h)`. -/
theorem todd_mul_todd {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] (a b : R)
    (hab : a + b ≠ 0) :
    rescale a (bernoulli'PowerSeries R) * rescale b (bernoulli'PowerSeries R) =
      rescale (a + b) (bernoulli'PowerSeries R) *
        (1 + C (a * b) * PowerSeries.mk (nodeCoeff a b)) := by
  let F := bernoulli'PowerSeries R
  let E := fun x : R => rescale x (rescale (-1 : R) (exp R))
  have hF : ∀ x : R, rescale x F * (1 - E x) = C x * X := fun x => by
    have h := congrArg (rescale x) (TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg R)
    rwa [map_mul, map_sub, map_one, rescale_X] at h
  have hE : E (a + b) = E a * E b := by
    simp only [E, rescale_rescale]
    rw [exp_mul_exp_eq_exp_add]
    congr 2
    ring
  have hne : (C (a + b) * X : R⟦X⟧) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, map_eq_zero_iff _ C_injective]) X_ne_zero
  apply mul_left_cancel₀ hne
  have h1 := hF a
  have h2 := hF b
  have h3 := hF (a + b)
  rw [hE] at h3
  have h4 := add_mul_node_series a b
  have hc : (C (a * b) : R⟦X⟧) = C a * C b := map_mul _ _ _
  change _ * (rescale a F * rescale b F) = _ * (rescale (a + b) F * _)
  change _ = C b * rescale a F + C a * rescale b F - _ at h4
  rw [hc] at h4 ⊢
  linear_combination (-(rescale a F * rescale b F)) * h3 - (rescale (a + b) F * X) * h4 +
    rescale (a + b) F * rescale b F * h1 + rescale (a + b) F * rescale a F * h2 -
    rescale (a + b) F * (C a * X * h2 + rescale b F * (1 - E b) * h1)

end HodgeAtoms.SchemeGRR
