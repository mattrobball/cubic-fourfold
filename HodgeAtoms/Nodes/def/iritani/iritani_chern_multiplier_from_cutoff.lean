module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Int.Range
public import Mathlib.Order.Int.ConditionallyCompleteOrder

public section

namespace HodgeAtoms

/-- Cancelling the common lower cutoff gives the finite Chern multiplier,
with the numerator and denominator reversed when the shift changes sign. -/
@[blueprint "iritani_chern_multiplier_from_cutoff"]
theorem iritaniChernMultiplierFromCutoff {R : Type*} [CommMonoid R] (factor : ℤ → Rˣ)
    (q m : ℤ) (hm : -m ≤ min 0 q) :
    (∏ c ∈ Finset.Icc (-m) 0, factor c) / (∏ c ∈ Finset.Icc (-m) q, factor c) =
      iritaniChernMultiplier factor q := by
  have split (a b d : ℤ) (hab : a ≤ b) (hbd : b ≤ d) :
      (∏ c ∈ Finset.Icc a d, factor c) =
        (∏ c ∈ Finset.Icc a b, factor c) * ∏ c ∈ Finset.Ioc b d, factor c := by
    have parts : Finset.Icc a d = Finset.Icc a b ∪ Finset.Ioc b d := by
      ext c
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have disj : Disjoint (Finset.Icc a b) (Finset.Ioc b d) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (not_lt_of_ge (Finset.mem_Icc.mp h₁).2) (Finset.mem_Ioc.mp h₂).1
    rw [parts, Finset.prod_union disj]
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [split (-m) q 0 (le_trans hm (min_le_right _ _)) hq.le]
    simp [iritaniChernMultiplier, hq, div_eq_mul_inv, mul_left_comm, mul_comm]
  · simp [iritaniChernMultiplier]
  · rw [split (-m) 0 q (le_trans hm (min_le_left _ _)) hq.le]
    simp [iritaniChernMultiplier, hq.not_gt, hq.ne', div_eq_mul_inv, mul_comm]

end HodgeAtoms
