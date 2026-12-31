module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The complex scalar coefficient of `ρ` in Iritani's initial value
`h_j = 2π i (j + 1/2) ρ / (r - 1)`. The natural indices are cast to the
reals before the half, subtraction, and division are formed. The surrounding
master-data statement supplies `r ≥ 2` and its ordinary range `j ≤ r - 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar"]
noncomputable def hScalar (r j : ℕ) : ℂ :=
  Complex.ofReal
    (2 * Real.pi * (((j : ℝ) + 1 / 2) / ((r : ℝ) - 1))) * Complex.I

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
