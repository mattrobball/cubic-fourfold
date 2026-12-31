module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.novikov_substitution_degree

public section

namespace HodgeAtoms

/-- Rescaling the Laurent exponent preserves the weight, and reduction of the
weight identity modulo two recovers the required bulk parity. -/
theorem sliceDegree_rescale {K : Type} (δ : K → ℕ) (w : K → ℤ)
    (hw : ∀ j, w j = (δ j : ℤ)) (n : K →₀ ℕ) (q : ℕ) (g du stride k : ℤ)
    (heven : Even g) (hdu : du * stride = -2)
    (h : g - 2 * k + n.sum (fun j m => (m : ℤ) * (2 - w j)) = 2 - (q : ℤ)) :
    g + du * (stride * k) + n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) =
        2 - (q : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = (q : ZMod 2) := by
  simp only [hw] at h
  constructor
  · rw [← mul_assoc, hdu, neg_mul, ← sub_eq_add_neg]
    exact h
  have hg : (g : ZMod 2) = 0 := by
    obtain ⟨t, ht⟩ := heven
    rw [ht, ← two_mul, Int.cast_mul, Int.cast_ofNat, zmod2_two_eq_zero, zero_mul]
  have hs : ((n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ))) : ℤ) : ZMod 2) =
      n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) := by
    rw [Finsupp.sum, Finsupp.sum]
    push_cast [zmod2_two_eq_zero, zmod2_neg_eq_self]
    simp only [zero_sub, zmod2_neg_eq_self]
  have hc := congrArg (fun z : ℤ => (z : ZMod 2)) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    hg, hs, zmod2_two_eq_zero, zero_mul, zero_sub, zero_add, zmod2_neg_eq_self] at hc
  exact hc

end HodgeAtoms
