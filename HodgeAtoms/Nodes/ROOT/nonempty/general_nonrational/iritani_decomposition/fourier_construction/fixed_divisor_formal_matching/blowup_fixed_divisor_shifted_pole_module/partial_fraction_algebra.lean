module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Finset.Insert
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.CharZero.Defs

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

/-- A product of inverses of linearly spaced complex multiples of a unit is a
complex-linear combination of the single inverses times the inverse unit raised to the
number of factors minus one. Here `u k = x + k • z` in a commutative `ℂ`-algebra, with
`z` a unit. This is the algebraic input that turns a cleared denominator into simple
poles. -/
theorem prod_inv_linear {R : Type*} [CommRing R] [Algebra ℂ R] (z : Rˣ) (x : R) (u : ℕ → Rˣ)
    (hu : ∀ k, (u k : R) = x + (k : ℂ) • (z : R)) (K : Finset ℕ) (hK : K.Nonempty) :
    ∃ c : ℕ → ℂ, ∏ k ∈ K, ((u k)⁻¹ : Rˣ).val =
      ∑ k ∈ K, c k • (((z⁻¹ : Rˣ).val) ^ (K.card - 1) * ((u k)⁻¹ : Rˣ).val) := by
  classical
  have two : ∀ k a : ℕ, k ≠ a → ((u k)⁻¹ : Rˣ).val * ((u a)⁻¹ : Rˣ).val =
      ((k : ℂ) - a)⁻¹ • ((z⁻¹ : Rˣ).val * (((u a)⁻¹ : Rˣ).val - ((u k)⁻¹ : Rˣ).val)) := by
    intro k a hka
    have h0 : (k : ℂ) - a ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => hka (Nat.cast_injective h)
    have hd : (u k : R) - (u a : R) = ((k : ℂ) - a) • (z : R) := by
      rw [hu, hu, sub_smul]
      ring
    have e : ((u a)⁻¹ : Rˣ).val - ((u k)⁻¹ : Rˣ).val =
        ((u k : R) - (u a : R)) * (((u k)⁻¹ : Rˣ).val * ((u a)⁻¹ : Rˣ).val) := by
      have h1 := (u k).mul_inv
      have h2 := (u a).mul_inv
      linear_combination (-((u a)⁻¹ : Rˣ).val) * h1 + ((u k)⁻¹ : Rˣ).val * h2
    rw [e, hd, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ h0, one_smul,
      ← mul_assoc, z.inv_mul, one_mul]
  induction hK using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => 1, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun k => if k = a then ∑ l ∈ s, c l * ((l : ℂ) - a)⁻¹
        else -(c k * ((k : ℂ) - a)⁻¹), ?_⟩
    have hcard : (Finset.cons a s ha).card - 1 = (s.card - 1) + 1 := by
      rw [Finset.card_cons, Nat.add_sub_cancel]
      exact (Nat.sub_add_cancel hs.card_pos).symm
    simp only []
    rw [Finset.prod_cons, hc, Finset.sum_cons, hcard, ite_eq_left rfl, Finset.sum_smul,
      Finset.mul_sum, pow_succ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : k ≠ a := fun h => ha (h ▸ hk)
    rw [ite_eq_right hka, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have hdiff : ((z⁻¹ : Rˣ).val ^ (s.card - 1) * (z⁻¹ : Rˣ).val) *
          ((u a)⁻¹ : Rˣ).val -
        ((z⁻¹ : Rˣ).val ^ (s.card - 1) * (z⁻¹ : Rˣ).val) *
          ((u k)⁻¹ : Rˣ).val =
        ((z⁻¹ : Rˣ).val ^ (s.card - 1)) *
          ((z⁻¹ : Rˣ).val * (((u a)⁻¹ : Rˣ).val - ((u k)⁻¹ : Rˣ).val)) := by ring
    rw [hdiff, ← smul_smul]
    conv_rhs => rw [← mul_smul_comm]
    rw [← two k a hka, mul_smul_comm]
    congr 1
    ring

/-- Cancel an element with a left-cancellation property out of a convolution relation
between a polynomial and a two-sided sequence. -/
theorem conv_cancel_regular {H : Type*} [Ring H] (E : H) (hE : ∀ x, E * x = 0 → x = 0)
    (P : Polynomial H) (c : ℤ → H) (i : ℤ)
    (h : P.sum (fun j a => E * a * c (i - j)) = 0) :
    P.sum (fun j a => a * c (i - j)) = 0 := by
  apply hE
  rw [Polynomial.sum_def] at h ⊢
  rw [Finset.mul_sum]
  simpa only [mul_assoc] using h

end HodgeAtoms
