module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Finsupp.SMul

@[expose] public noncomputable section

namespace HodgeAtoms.FormalLoop

variable {𝕜 : Type} [CommRing 𝕜] {C : Type} [AddCommGroup C] [Module 𝕜 C]
  (G : ℤ → Submodule 𝕜 C) {M : Type} [AddCommMonoid M] (degM : M →+ ℤ)
  {ι : Type} (degι : ι → ℤ)

/-- The module with monomials `Q^m x_i`, `m ∈ M`, `i ∈ ι`, and coefficients in `C`. With `ι = ℤ`
and `x_k = z^k` it is the module of loops in `C` that are polynomial in `Q` and `z^(±1)`. -/
abbrev LoopPolynomials (C : Type*) [AddCommGroup C] (M ι : Type*) : Type _ := M →₀ ι →₀ C



end HodgeAtoms.FormalLoop
