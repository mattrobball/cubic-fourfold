module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Module

public section
open scoped BigOperators
namespace HodgeAtoms

/-- Sum over the glued class by selecting the sum of the two branch degrees.
Terms outside the stable represented locus must vanish. -/
theorem qrrFlowGRRSupportedSum {H : Type*} [Add H] [DecidableEq H]
    (D L R : Finset H) (p : H → H → Prop) [DecidableRel p]
    (x : H → H → H → ℂ) (y : H → H → ℂ)
    (h : ∀ a ∈ L, ∀ b ∈ R, a + b ∈ D → p a b → x (a+b) a b = y a b)
    (hz : ∀ a ∈ L, ∀ b ∈ R, ¬ (a+b ∈ D ∧ p a b) → y a b = 0) :
    (∑ d ∈ D, ∑ a ∈ L, ∑ b ∈ R, if a + b = d ∧ p a b then x d a b else 0) =
      ∑ a ∈ L, ∑ b ∈ R, y a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hp : p a b
  · simp only [hp, and_true, Finset.sum_ite_eq]
    split
    · exact h a ha b hb ‹_› hp
    · exact (hz a ha b hb fun w => ‹a + b ∉ D› w.1).symm
  · simpa only [hp, and_false, if_false, Finset.sum_const_zero] using
      (hz a ha b hb fun w => hp w.2).symm

/-- Recombine the branch sums inside the signed inverse-twist convolution. -/
theorem qrrFlowGRRConvolutionSum {H I : Type*} [Fintype I]
    (L R : Finset H) (D r s : ℕ) (sign : ℤ) (deg : I → ℕ)
    (A : H → I → ℕ → ℕ → ℂ) (B : H → I → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ L, ∑ b ∈ R, sign • ∑ e : I, (-1 : ℤ) ^ deg e •
      ∑ u ∈ Finset.range (D+1), ∑ v ∈ Finset.range (D+1),
        if u ≤ r ∧ v ≤ s then
          ((-1 : ℂ) ^ u * (u.factorial : ℂ)⁻¹) *
            ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
              A a e i h * B b e u v (r-u-i) (s-v-h)
        else 0) =
      sign • ∑ e : I, (-1 : ℤ) ^ deg e •
        ∑ u ∈ Finset.range (D+1), ∑ v ∈ Finset.range (D+1),
          if u ≤ r ∧ v ≤ s then
            ((-1 : ℂ) ^ u * (u.factorial : ℂ)⁻¹) *
              ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
                (∑ a ∈ L, A a e i h) * (∑ b ∈ R, B b e u v (r-u-i) (s-v-h))
          else 0 := by
  rw [← Finset.sum_product', ← Finset.smul_sum, Finset.sum_comm]
  refine congrArg (sign • ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [← Finset.smul_sum, Finset.sum_comm]
  refine congrArg (((-1 : ℤ) ^ deg e) • ·) (Finset.sum_congr rfl fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : u ≤ r ∧ v ≤ s
  · simp only [if_pos h]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum R (fun b => B b e u v (r-u-i) (s-v-k)) (A a e i k)).symm
  · simp only [if_neg h, Finset.sum_const_zero]

end HodgeAtoms
