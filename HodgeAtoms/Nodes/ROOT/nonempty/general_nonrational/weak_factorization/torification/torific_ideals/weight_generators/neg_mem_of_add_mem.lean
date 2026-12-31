module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Set.Defs
import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- Step C (pure arithmetic): a subset `S` of `ℤ` containing `0`, closed under addition,
and containing a positive integer `a` and a negative integer `-b` is closed under negation.
Indeed `-d = (b - 1) • d + d • (-b)` for `d > 0` and `-d = (-d) • a + (a - 1) • d` for
`d < 0`, where `n • x` means the sum of `n` copies of `x`. -/
theorem neg_mem_of_add_mem_of_pos_neg {S : Set ℤ} (h0 : (0 : ℤ) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) {a b : ℤ} (ha : 0 < a) (haS : a ∈ S)
    (hb : 0 < b) (hbS : -b ∈ S) : ∀ d ∈ S, -d ∈ S := by
  have hcopies : ∀ (n : ℕ) (x : ℤ), x ∈ S → (n : ℤ) * x ∈ S := by
    intro n x hx
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      have hsucc : ((k + 1 : ℕ) : ℤ) * x = (k : ℤ) * x + x := by push_cast; ring
      rw [hsucc]
      exact hadd _ ih _ hx
  intro d hd
  by_cases hd0 : d = 0
  · rw [hd0]; simpa using h0
  by_cases hdpos : 0 < d
  · have h1 : (((b - 1).toNat : ℕ) : ℤ) * d ∈ S := hcopies _ _ hd
    have h2 : (d.toNat : ℤ) * (-b) ∈ S := hcopies _ _ hbS
    have hsum := hadd _ h1 _ h2
    have heq : (((b - 1).toNat : ℕ) : ℤ) * d + (d.toNat : ℤ) * (-b) = -d := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ b - 1),
        Int.toNat_of_nonneg hdpos.le]
      push_cast
      ring
    rwa [heq] at hsum
  · have hdneg : d < 0 := by omega
    have h1 : ((-d).toNat : ℤ) * a ∈ S := hcopies _ _ haS
    have h2 : (((a - 1).toNat : ℕ) : ℤ) * d ∈ S := hcopies _ _ hd
    have hsum := hadd _ h1 _ h2
    have heq : ((-d).toNat : ℤ) * a + (((a - 1).toNat : ℕ) : ℤ) * d = -d := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -d),
        Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ a - 1)]
      push_cast
      ring
    rwa [heq] at hsum

end HodgeAtoms
