module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The scalar exponential phase in the Fourier eigenvalue formula. The
arguments are ordinary natural-number indices; the divisions are performed
in the reals after casting. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase"]
noncomputable def lambdaPhase (r j : ℕ) : ℂ :=
  Complex.exp (Complex.ofReal
    (-2 * Real.pi * (((j : ℝ) + (r : ℝ) / 2) / ((r : ℝ) - 1))) * Complex.I)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
