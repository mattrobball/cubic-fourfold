module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- Unfolding equation for `qPhase`. -/
theorem qPhase_def (r j : ℕ) :
    qPhase r j =
      Complex.exp (Complex.ofReal
        (Real.pi * ((j : ℝ) * (r : ℝ) + 1 / 2) / ((r : ℝ) - 1)) * Complex.I) := by
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
