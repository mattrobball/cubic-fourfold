module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Basic

public section

namespace HodgeAtoms

/-- The weight vector on homogeneous coordinates of `ℙⁿ` obtained by extending diagonal
affine weights by weight `0` on the extra coordinate `X₀`. -/
def projectiveExtensionWeights (n : ℕ) (weights : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons 0 weights

/-- The extended weight on the extra coordinate `X₀` is `0`. -/
theorem projectiveExtensionWeights_zero (n : ℕ) (weights : Fin n → ℤ) :
    projectiveExtensionWeights n weights 0 = 0 := by
  rfl

/-- The extended weights on the remaining coordinates are the original weights. -/
theorem projectiveExtensionWeights_succ (n : ℕ) (weights : Fin n → ℤ) (i : Fin n) :
    projectiveExtensionWeights n weights i.succ = weights i := by
  rfl

end HodgeAtoms
