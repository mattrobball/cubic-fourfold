module

public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace HodgeAtoms

/-- Replacing a right normal class by its central part in a recurrence
costs a power of its characteristic polynomial. Only the difference needs
to act nilpotently on the negative tail. -/
theorem negative_convolution_of_normal_recurrence
    {B ι : Type*} [Ring B] (s : Finset ι) (k i : ι → ℕ) (c : ι → B)
    (L E : B) (hc : ∀ j x, Commute (c j) x) (hL : ∀ x, Commute L x)
    (b : ℤ → B) (m : ℕ)
    (hd : ∀ t : ℤ, t < 0 → b t * (L - E) ^ m = 0)
    (h : ∀ t : ℤ, t < 0 → ∑ j ∈ s, c j * (b (t - k j) * E ^ i j) = 0) :
    let P : Polynomial B := ∑ j ∈ s, Polynomial.monomial (k j) (c j * L ^ i j)
    ∀ t : ℤ, t < 0 → (P ^ m).sum (fun n a => a * b (t - n)) = 0 := by
  intro P
  let conv (u : ℤ → B) (t : ℤ) : Polynomial B →+ B :=
    { toFun := fun Q => Q.sum fun n a => a * u (t - n)
      map_zero' := Polynomial.sum_zero_index _
      map_add' := fun Q R => Polynomial.sum_add_index Q R _ (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _) }
  have mono (u : ℤ → B) (t : ℤ) (n : ℕ) (a : B) :
      conv u t (Polynomial.monomial n a) = a * u (t - n) :=
    Polynomial.sum_monomial_index a (fun j x => x * u (t - j)) (zero_mul _)
  have comp (u : ℤ → B) (t : ℤ) (Q R : Polynomial B) :
      conv u t (Q * R) = conv (fun z => conv u z R) t Q := by
    induction Q using Polynomial.induction_on' with
    | add A B ha hb => rw [add_mul, map_add, ha, hb, map_add]
    | monomial n a =>
      refine Eq.trans ?_ (mono (fun z => conv u z R) t n a).symm
      change conv u t (Polynomial.monomial n a * R) = a * conv u (t - n) R
      induction R using Polynomial.induction_on' with
      | add A B ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
      | monomial l x =>
        rw [Polynomial.monomial_mul_monomial, mono, mono, Nat.cast_add, ← sub_sub, mul_assoc]
  let d := L - E
  have he : Commute E d := (hL E).symm.sub_right (Commute.refl E)
  have hl : Commute L d := hL d
  have step (u : ℤ → B) (t : ℤ) :
      conv u t P = ∑ j ∈ s, (c j * L ^ i j) * u (t - k j) := by
    dsimp only [P]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => mono _ _ _ _
  change ∀ t : ℤ, t < 0 → conv b t (P ^ m) = 0
  induction m generalizing b with
  | zero =>
    intro t ht
    rw [pow_zero, ← Polynomial.monomial_zero_one, mono, Nat.cast_zero, sub_zero, one_mul]
    simpa only [pow_zero, mul_one] using hd t ht
  | succ m ih =>
    let u := fun z => conv b z P
    have hu (t : ℤ) (ht : t < 0) : u t * d ^ m = 0 := by
      change conv b t P * d ^ m = 0
      rw [step, Finset.sum_mul]
      refine Eq.trans (Finset.sum_congr rfl ?_) (show
        (∑ j ∈ s, (c j * (b (t - k j) * E ^ i j)) * d ^ m) = 0 by
          rw [← Finset.sum_mul, h t ht, zero_mul])
      intro j _
      let x := b (t - k j)
      have hx : x * d ^ m * d = 0 := by
        rw [mul_assoc, ← pow_succ]
        exact hd _ (by omega)
      obtain ⟨q, hq⟩ := (hL E).sub_dvd_pow_sub_pow (i j)
      have heq : x * d ^ m * L ^ i j = x * d ^ m * E ^ i j := by
        rw [← sub_eq_zero, ← mul_sub, hq, ← mul_assoc, hx, zero_mul]
      change (c j * L ^ i j) * x * d ^ m = c j * (x * E ^ i j) * d ^ m
      rw [mul_assoc (c j), ((hL x).pow_left _).eq, mul_assoc (c j), mul_assoc (c j),
        mul_assoc x, mul_assoc x, ((hl.pow_left _).pow_right _).eq,
        ((he.pow_left _).pow_right _).eq, ← mul_assoc x, ← mul_assoc x, heq]
    have hr (t : ℤ) (ht : t < 0) : ∑ j ∈ s, c j * (u (t - k j) * E ^ i j) = 0 := by
      simp only [u, step, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hz := congrArg (fun x => (c l * L ^ i l) * x) (h (t - k l) (by omega))
      rw [Finset.mul_sum, mul_zero] at hz
      refine Eq.trans (Finset.sum_congr rfl ?_) hz
      intro j _
      rw [sub_right_comm t, mul_assoc (c l * L ^ i l), ← mul_assoc (c j),
        (hc j _).eq, mul_assoc]
    intro t ht
    rw [pow_succ, comp]
    exact ih u hu hr t ht

end HodgeAtoms
