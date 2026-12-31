module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.node_recursion
public import Mathlib.Algebra.Module.LinearMap.End
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import Mathlib.Tactic

public section

open PowerSeries Finset

namespace HodgeAtoms.SchemeGRR

theorem todd_recursion (k : ℕ) :
    (k : ℚ) * (bernoulli' k / k.factorial) =
      ∑ p ∈ antidiagonal k, toddLog p.1 * (bernoulli' p.2 / p.2.factorial) := by
  have h := congrArg (coeff k) todd_mul_toddLog
  rw [mul_comm, coeff_mul] at h
  have hB : ∀ n, coeff n (bernoulli'PowerSeries ℚ) = bernoulli' n / n.factorial := fun n => by
    simp [bernoulli'PowerSeries]
  simp only [coeff_mk, hB] at h
  rw [h]
  cases k with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, PowerSeries.coeff_derivative, hB]
    push_cast
    ring

/-- The Todd class of a family with a node, as operators. `K` is the dualizing class, `a` and `b`
the normal branch classes of the node, `i` the pushforward from the node and `s` the pullback to
it. A sequence `P` with the logarithmic derivative of the Todd class of the family is the Todd
class of `-K` plus the node correction. -/
@[blueprint "scheme_grr.node_operators"]
theorem node_operators {M Z : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup Z] [Module ℚ Z]
    (K : Module.End ℚ M) (a b : Module.End ℚ Z) (hab : Commute a b)
    (i : Z →ₗ[ℚ] M) (s : M →ₗ[ℚ] Z) (his : s ∘ₗ i = a * b) (hKi : K ∘ₗ i = 0)
    (hsK : s ∘ₗ K = 0) (P : ℕ → Module.End ℚ M) (hP0 : P 0 = 1)
    (hP : ∀ k : ℕ, (k : ℚ) • P k = ∑ p ∈ antidiagonal k,
      (toddLog p.1 • ((-K) ^ p.1 -
        ((-1) ^ p.1 * p.1.factorial : ℚ) • (i ∘ₗ nodeChern a b p.1 ∘ₗ s))) * P p.2) (k : ℕ) :
    P k = (bernoulli' k / k.factorial : ℚ) • (-K) ^ k + i ∘ₗ nodeCoeff a b k ∘ₗ s := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hP0, nodeCoeff_zero]
    simp
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hKpi : ∀ j : ℕ, 1 ≤ j → LinearMap.comp ((-K) ^ j) i = 0 := fun j hj => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.neg_comp, hKi, neg_zero,
      LinearMap.comp_zero]
  have hsKp : ∀ j : ℕ, 1 ≤ j → LinearMap.comp s ((-K) ^ j) = 0 := fun j hj => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, LinearMap.comp_neg, hsK,
      neg_zero, LinearMap.zero_comp]
  have key : (k : ℚ) • P k =
      (k : ℚ) • ((bernoulli' k / k.factorial : ℚ) • (-K) ^ k + i ∘ₗ nodeCoeff a b k ∘ₗ s) := by
    rw [hP k, smul_add, smul_smul, todd_recursion, sum_smul]
    have hr : (k : ℚ) • (i ∘ₗ nodeCoeff a b k ∘ₗ s) = i ∘ₗ ((k : ℚ) • nodeCoeff a b k) ∘ₗ s := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul]
    rw [hr, node_recursion a b hab k]
    have hsum : ∀ f : ℕ × ℕ → Module.End ℚ Z, i ∘ₗ (∑ p ∈ antidiagonal k, f p) ∘ₗ s =
        ∑ p ∈ antidiagonal k, i ∘ₗ f p ∘ₗ s := fun f => by
      ext x; simp [LinearMap.sum_apply, map_sum]
    rw [hsum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨j, l⟩ := p
    have hjl : j + l = k := mem_antidiagonal.mp hp
    dsimp only
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [toddLog_zero]
    rw [ih l (by omega)]
    have h1 : (-K) ^ j * ((bernoulli' l / l.factorial : ℚ) • (-K) ^ l +
        i ∘ₗ nodeCoeff a b l ∘ₗ s) = (bernoulli' l / l.factorial : ℚ) • (-K) ^ k := by
      rw [mul_add, mul_smul_comm, ← pow_add, hjl, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
        hKpi j hj, LinearMap.zero_comp, add_zero]
    have h2 : (i ∘ₗ nodeChern a b j ∘ₗ s) * ((bernoulli' l / l.factorial : ℚ) • (-K) ^ l +
        i ∘ₗ nodeCoeff a b l ∘ₗ s) =
        i ∘ₗ (nodeChern a b j * ((if l = 0 then 1 else 0) + a * b * nodeCoeff a b l)) ∘ₗ s := by
      have h3 : s ∘ₗ ((bernoulli' l / l.factorial : ℚ) • (-K) ^ l + i ∘ₗ nodeCoeff a b l ∘ₗ s) =
          ((if l = 0 then 1 else 0) + a * b * nodeCoeff a b l) ∘ₗ s := by
        rw [LinearMap.comp_add, LinearMap.add_comp, ← LinearMap.comp_assoc, his,
          Module.End.mul_eq_comp (a * b), LinearMap.comp_assoc]
        congr 1
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · ext x; simp
        · rw [LinearMap.comp_smul, hsKp l hl, ite_eq_right hl.ne', smul_zero, LinearMap.zero_comp]
      rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, h3]
      rfl
    rw [smul_mul_assoc, sub_mul, h1, smul_mul_assoc, h2, smul_sub, smul_smul, smul_smul,
      LinearMap.smul_comp, LinearMap.comp_smul, sub_eq_add_neg, neg_smul]
  exact smul_right_injective _ hk0 key

end HodgeAtoms.SchemeGRR
