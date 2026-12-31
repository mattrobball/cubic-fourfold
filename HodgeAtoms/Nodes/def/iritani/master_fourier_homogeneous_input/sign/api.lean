module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign

public section

namespace HodgeAtoms

/-- The cross count of two lists, written out. -/
theorem monomialCrossCount_def {J : Type*} [LinearOrder J] (w : J → ℤ) (l₁ l₂ : List J) :
    monomialCrossCount w l₁ l₂ =
      (l₁.map fun x => l₂.countP (fun y => decide (Odd (w x) ∧ Odd (w y) ∧ y < x))).sum := by
  rfl

end HodgeAtoms
