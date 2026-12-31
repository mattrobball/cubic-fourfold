module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.node_product
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

public section

open PowerSeries Finset

namespace HodgeAtoms.SchemeGRR

/-- The coefficients of the logarithmic derivative `t f'(t) / f(t)` of the Todd series `f`. -/
@[blueprint "scheme_grr.todd_log"]
noncomputable def toddLog (j : ℕ) : ℚ :=
  coeff j (X * PowerSeries.derivative (bernoulli'PowerSeries ℚ) * (bernoulli'PowerSeries ℚ)⁻¹)

theorem toddLog_zero : toddLog 0 = 0 := by
  rw [toddLog, mul_assoc, coeff_zero_X_mul]

theorem todd_mul_toddLog :
    bernoulli'PowerSeries ℚ * PowerSeries.mk toddLog =
      X * PowerSeries.derivative (bernoulli'PowerSeries ℚ) := by
  have h : PowerSeries.mk toddLog =
      X * PowerSeries.derivative (bernoulli'PowerSeries ℚ) * (bernoulli'PowerSeries ℚ)⁻¹ := by
    ext j; rw [coeff_mk, toddLog]
  have h0 : constantCoeff (bernoulli'PowerSeries ℚ) ≠ 0 := by
    rw [TauCeti.constantCoeff_bernoulli'PowerSeries]; exact one_ne_zero
  rw [h, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]

/-- The degree `j` part of the Chern character of the structure sheaf of a node with normal
branch classes `a` and `b`, divided by `a b`. -/
@[blueprint "scheme_grr.node_chern"]
noncomputable def nodeChern {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | k + 2 => ∑ i ∈ range (k + 1),
      ((-1) ^ k / ((i + 1).factorial * (k - i + 1).factorial) : ℚ) • (a ^ i * b ^ (k - i))

theorem nodeChern_zero {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) : nodeChern a b 0 = 0 := by
  rw [nodeChern]

theorem nodeChern_one {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) : nodeChern a b 1 = 0 := by
  rw [nodeChern]

theorem nodeChern_add_two {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) (k : ℕ) :
    nodeChern a b (k + 2) = ∑ i ∈ range (k + 1),
      ((-1) ^ k / ((i + 1).factorial * (k - i + 1).factorial) : ℚ) • (a ^ i * b ^ (k - i)) := by
  rw [nodeChern]

theorem map_nodeChern {R S : Type*} [Ring R] [Algebra ℚ R] [Ring S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (a b : R) (k : ℕ) : φ (nodeChern a b k) = nodeChern (φ a) (φ b) k := by
  match k with
  | 0 => rw [nodeChern_zero, nodeChern_zero, map_zero]
  | 1 => rw [nodeChern_one, nodeChern_one, map_zero]
  | k + 2 => simp [nodeChern_add_two, map_sum]

theorem mul_nodeChern {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R) (j : ℕ) (hj : 1 ≤ j) :
    ((-1) ^ j * j.factorial : ℚ) • (a * b * nodeChern a b j) = (a + b) ^ j - a ^ j - b ^ j := by
  match j, hj with
  | 1, _ => rw [nodeChern_one]; simp
  | k + 2, _ =>
    have hs : (a + b) ^ (k + 2) - a ^ (k + 2) - b ^ (k + 2) = ∑ i ∈ range (k + 1),
        a ^ (i + 1) * b ^ (k + 2 - (i + 1)) * ((k + 2).choose (i + 1) : R) := by
      rw [add_pow, sum_range_succ, sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_self, Nat.choose_self]
      ring
    rw [nodeChern_add_two, hs, mul_sum, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    have hc : ((k + 2).choose (i + 1) : ℚ) * ((i + 1).factorial * (k - i + 1).factorial) =
        (k + 2).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ k + 2 by omega)
      rw [show k + 2 - (i + 1) = k - i + 1 by omega] at h
      rw [← mul_assoc]; exact_mod_cast h
    have hq : ((-1) ^ (k + 2) * (k + 2).factorial : ℚ) *
        ((-1) ^ k / ((i + 1).factorial * (k - i + 1).factorial)) = (k + 2).choose (i + 1) := by
      have h1 : ((i + 1).factorial * (k - i + 1).factorial : ℚ) ≠ 0 := by positivity
      rw [← hc]
      field_simp
      have h2 : ((-1) ^ (k + 2) * (-1) ^ k : ℚ) = 1 := by
        rw [← pow_add, Even.neg_one_pow ⟨k + 1, by ring⟩]
      linear_combination ((k + 2).choose (i + 1) : ℚ) * h2
    rw [mul_smul_comm, smul_smul, hq, show k + 2 - (i + 1) = k - i + 1 by omega,
      Algebra.smul_def, map_natCast]
    ring

/-- The recursion satisfied by the node corrections. -/
theorem node_recursion_domain {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] (a b : R)
    (hab : a + b ≠ 0) (hm : a * b ≠ 0) (k : ℕ) :
    (k : R) * nodeCoeff a b k =
      ∑ p ∈ antidiagonal k, (-(toddLog p.1 * ((-1) ^ p.1 * p.1.factorial)) : ℚ) •
        nodeChern a b p.1 * ((if p.2 = 0 then 1 else 0) + a * b * nodeCoeff a b p.2) := by
  let F := bernoulli'PowerSeries R
  let Γ : R⟦X⟧ := PowerSeries.map (algebraMap ℚ R) (PowerSeries.mk toddLog)
  let D : Derivation R R⟦X⟧ R⟦X⟧ := PowerSeries.derivative
  have hF : PowerSeries.map (algebraMap ℚ R) (bernoulli'PowerSeries ℚ) = F := by
    ext n; simp [F, bernoulli'PowerSeries]
  have hD : X * D F = F * Γ := by
    have h := congrArg (PowerSeries.map (algebraMap ℚ R)) todd_mul_toddLog
    rw [map_mul, map_mul, hF, map_X] at h
    rw [h]
    congr 1
    ext n
    simp [D, F, PowerSeries.coeff_derivative, bernoulli'PowerSeries]
  have hDr : ∀ x : R, X * D (rescale x F) = rescale x F * rescale x Γ := fun x => by
    rw [← map_mul, ← hD]
    exact (PowerSeries.rescale_X_mul_derivative x F).symm
  let T : R⟦X⟧ := PowerSeries.mk fun j =>
    (-(toddLog j * ((-1) ^ j * j.factorial)) : ℚ) • nodeChern a b j
  let H : R⟦X⟧ := PowerSeries.mk (nodeCoeff a b)
  have hT : C (a * b) * T = rescale a Γ + rescale b Γ - rescale (a + b) Γ := by
    ext j
    simp only [T, Γ, map_sub, map_add, coeff_C_mul, coeff_mk, coeff_rescale, coeff_map]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [toddLog_zero]
    · have h := mul_nodeChern a b j hj
      rw [neg_smul, mul_neg, mul_smul, mul_smul_comm, mul_smul_comm, h, Algebra.smul_def]
      ring
  have hP := todd_mul_todd a b hab
  change rescale a F * rescale b F = rescale (a + b) F * (1 + C (a * b) * H) at hP
  have hd := congrArg (fun y => X * D y) hP
  simp only [Derivation.leibniz, smul_eq_mul, map_add] at hd
  have hd1 : D (1 : R⟦X⟧) = 0 := Derivation.map_one_eq_zero _
  have hdc : D (C (a * b)) = 0 := PowerSeries.derivative_C
  rw [hd1, hdc] at hd
  have hS : rescale (a + b) F ≠ 0 := fun h => by
    have h' := congrArg (coeff 0) h
    simp [F, bernoulli'PowerSeries] at h'
  have hc : (C (a * b) : R⟦X⟧) ≠ 0 := by rwa [Ne, map_eq_zero_iff _ C_injective]
  have key : X * D H = T * (1 + C (a * b) * H) := by
    apply mul_left_cancel₀ hc
    apply mul_left_cancel₀ hS
    have ha := hDr a
    have hb := hDr b
    have hs := hDr (a + b)
    linear_combination -hd + rescale a F * hb + rescale b F * ha -
      (1 + C (a * b) * H) * hs + (rescale a Γ + rescale b Γ) * hP -
      rescale (a + b) F * (1 + C (a * b) * H) * hT
  have hk := congrArg (coeff k) key
  have hl : coeff k (X * D H) = (k : R) * nodeCoeff a b k := by
    cases k with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul]
      simp only [D, H, PowerSeries.coeff_derivative, coeff_mk]
      push_cast
      ring
  rw [hl, coeff_mul] at hk
  rw [hk]
  refine sum_congr rfl fun p _ => ?_
  simp only [T, H, map_add, coeff_mk, coeff_one, coeff_C_mul]

/-- The recursion satisfied by the node corrections, for commuting branch classes. -/
theorem node_recursion {R : Type*} [Ring R] [Algebra ℚ R] (a b : R) (h : Commute a b) (k : ℕ) :
    (k : ℚ) • nodeCoeff a b k =
      ∑ p ∈ antidiagonal k, (-(toddLog p.1 * ((-1) ^ p.1 * p.1.factorial)) : ℚ) •
        (nodeChern a b p.1 * ((if p.2 = 0 then 1 else 0) + a * b * nodeCoeff a b p.2)) := by
  let A := Algebra.adjoin ℚ ({a, b} : Set R)
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℚ <| by
    rintro x (rfl | rfl) y (rfl | rfl) _
    exacts [rfl, h.eq, h.eq.symm, rfl]
  let _ : CommSemiring A := IsMulCommutative.instCommSemiring
  let a' : A := ⟨a, Algebra.subset_adjoin (by simp)⟩
  let b' : A := ⟨b, Algebra.subset_adjoin (by simp)⟩
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R := A.val.comp (MvPolynomial.aeval ![a', b'])
  have ha : φ (MvPolynomial.X 0) = a := by simp [φ, a']
  have hb : φ (MvPolynomial.X 1) = b := by simp [φ, b']
  have hX : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h0 => by
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) h0
    norm_num at h1
  have h0 := congrArg φ (node_recursion_domain (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)
    (MvPolynomial.X 1) hX (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) k)
  rw [map_mul, map_natCast, map_nodeCoeff, ha, hb, map_sum] at h0
  rw [Algebra.smul_def, map_natCast, h0]
  refine sum_congr rfl fun p _ => ?_
  rw [map_mul, map_smul, map_nodeChern, map_add, map_mul, map_mul, map_nodeCoeff, ha, hb,
    smul_mul_assoc]
  congr 3
  split_ifs <;> simp

end HodgeAtoms.SchemeGRR
