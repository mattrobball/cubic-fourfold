module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms

public section

namespace HodgeAtoms

/-- A Borel class whose components away from a degree vanish is concentrated in that
degree. -/
theorem pureDegree_of_ne {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    {d : ℕ} {x : BorelCohomologyRing Z ℂ} (h : ∀ q, q ≠ d → x q = 0) : PureDegree d x := h

end HodgeAtoms
