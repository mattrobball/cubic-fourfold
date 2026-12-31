module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int

public section

namespace HodgeAtoms

/-- Raising the index of a Chern multiplier by one divides it by the next factor. -/
private theorem chernMultiplier_succ {R : Type*} [CommMonoid R] (u : ℤ → Rˣ) (b : ℤ) :
    iritaniChernMultiplier u (b + 1) * u (b + 1) = iritaniChernMultiplier u b := by
  have hdef (q : ℤ) : iritaniChernMultiplier u q = if q < 0 then ∏ c ∈ Finset.Ioc q 0, u c
    else if q = 0 then 1 else (∏ c ∈ Finset.Ioc 0 q, u c)⁻¹ := rfl
  have hneg {q : ℤ} (hq : q ≤ 0) : iritaniChernMultiplier u q = ∏ c ∈ Finset.Ioc q 0, u c := by
    rw [hdef]
    split_ifs with h₁ h₂
    · rfl
    · rw [h₂, Finset.Ioc_self, Finset.prod_empty]
    · omega
  have hpos {q : ℤ} (hq : 0 ≤ q) : iritaniChernMultiplier u q = (∏ c ∈ Finset.Ioc 0 q, u c)⁻¹ := by
    rw [hdef]
    split_ifs with h₁ h₂
    · omega
    · rw [h₂, Finset.Ioc_self, Finset.prod_empty, inv_one]
    · rfl
  rcases le_or_gt 0 b with hb | hb
  · have hs : Finset.Ioc 0 (b + 1) = insert (b + 1) (Finset.Ioc 0 b) := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hpos hb, hpos (by omega : (0 : ℤ) ≤ b + 1), hs, Finset.prod_insert (by simp), mul_inv,
      mul_right_comm, inv_mul_cancel, one_mul]
  · have hs : Finset.Ioc b 0 = insert (b + 1) (Finset.Ioc (b + 1) 0) := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hneg hb.le, hneg (by omega : b + 1 ≤ 0), hs, Finset.prod_insert (by simp), mul_comm]

/-- Chern multipliers form a cocycle: if a ring endomorphism moves the index of the factors by
`a`, then it takes the multiplier of `b` to the quotient of the multipliers of `a + b` and `a`. -/
@[blueprint "iritani_chern_multiplier_cocycle"]
theorem iritaniChernMultiplier_cocycle {B : Type*} [Ring B] (u : ℤ → (Subring.center B)ˣ)
    (t : B →+* B) (a : ℤ) (ht : ∀ c, t (u c).1.1 = (u (c + a)).1.1) (b : ℤ) :
    (iritaniChernMultiplier u a).1.1 * t (iritaniChernMultiplier u b).1.1 =
      (iritaniChernMultiplier u (a + b)).1.1 := by
  have hsucc (q : ℤ) : (iritaniChernMultiplier u (q + 1)).1.1 * (u (q + 1)).1.1 =
      (iritaniChernMultiplier u q).1.1 :=
    congrArg (fun v : (Subring.center B)ˣ => v.1.1) (chernMultiplier_succ u q)
  have hsuccT (q : ℤ) : t (iritaniChernMultiplier u (q + 1)).1.1 * (u (a + (q + 1))).1.1 =
      t (iritaniChernMultiplier u q).1.1 := by
    rw [← hsucc q, map_mul, ht, add_comm a (q + 1)]
  have hunit (c : ℤ) : IsUnit (u c).1.1 := (u c).isUnit.map (Subring.center B).subtype
  induction b using Int.induction_on with
  | zero =>
    have h1 : iritaniChernMultiplier u 0 = 1 := rfl
    rw [h1, add_zero]
    exact (congrArg _ (map_one t)).trans (mul_one _)
  | succ n ih =>
    refine (hunit (a + (n + 1))).mul_right_cancel ?_
    rw [mul_assoc, hsuccT, ih, ← add_assoc]
    exact (hsucc _).symm
  | pred n ih =>
    have h₁ := hsuccT (-n - 1)
    have h₂ := hsucc (a + (-n - 1))
    rw [show (-n - 1 + 1 : ℤ) = -n by ring] at h₁
    rw [show (a + (-n - 1) + 1 : ℤ) = a + -n by ring] at h₂
    rw [← h₁, ← mul_assoc, ih, h₂]

end HodgeAtoms
