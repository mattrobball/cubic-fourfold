module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Real.Sqrt

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- The real scalar prefactor `(r - 1)^(-1/2)` in the Fourier coefficient.
The natural number is cast to the reals before subtraction. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude"]
noncomputable def qAmplitude (r : ℕ) : ℝ :=
  (Real.sqrt ((r : ℝ) - 1))⁻¹

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
