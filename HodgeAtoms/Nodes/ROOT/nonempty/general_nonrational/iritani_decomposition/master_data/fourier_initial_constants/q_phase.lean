module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The scalar exponential phase in the Fourier coefficient formula. The
arguments are ordinary natural-number indices; the divisions are performed
in the reals after casting. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase"]
noncomputable def qPhase (r j : ℕ) : ℂ :=
  Complex.exp (Complex.ofReal
    (Real.pi * ((j : ℝ) * (r : ℝ) + 1 / 2) / ((r : ℝ) - 1)) * Complex.I)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
