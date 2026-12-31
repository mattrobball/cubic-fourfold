module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Rat

public section

namespace HodgeAtoms

/-- A graded-symmetric evaluation vanishes on a list containing an odd letter twice:
moving the second occurrence next to the first changes the sign, so the value is its
own negative. -/
theorem evaluate_eq_zero_of_odd_repeat {I R : Type*} [AddCommGroup R] [Module ℚ R]
    (odd : I → Bool) (C : List I → R)
    (hsym : ∀ (l₁ : List I) (x y : I) (l₂ : List I),
      C (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          C (l₁ ++ y :: x :: l₂))
    (a : I) (ha : odd a = true) (l₁ l₂ l₃ : List I) :
    C (l₁ ++ a :: l₂ ++ a :: l₃) = 0 := by
  induction l₂ generalizing l₁ with
  | nil =>
    rw [List.append_assoc]
    show C (l₁ ++ a :: a :: l₃) = 0
    have h := hsym l₁ a a l₃
    simp [ha] at h
    have h2 : (2 : ℚ) • C (l₁ ++ a :: a :: l₃) = 0 := by
      rw [two_smul]
      have hc := congrArg (fun y => C (l₁ ++ a :: a :: l₃) + y) h
      simpa using hc
    calc C (l₁ ++ a :: a :: l₃) =
          (2 : ℚ)⁻¹ • ((2 : ℚ) • C (l₁ ++ a :: a :: l₃)) := by
          rw [smul_smul, inv_mul_cancel₀ (by decide : (2 : ℚ) ≠ 0), one_smul]
      _ = 0 := by rw [h2, smul_zero]
  | cons b t ih =>
    rw [List.append_assoc]
    show C (l₁ ++ a :: b :: (t ++ a :: l₃)) = 0
    rw [hsym l₁ a b (t ++ a :: l₃)]
    have hpre : l₁ ++ b :: a :: (t ++ a :: l₃) = (l₁ ++ [b]) ++ a :: t ++ a :: l₃ := by
      simp [List.append_assoc]
    rw [hpre, ih (l₁ ++ [b]), smul_zero]

end HodgeAtoms
