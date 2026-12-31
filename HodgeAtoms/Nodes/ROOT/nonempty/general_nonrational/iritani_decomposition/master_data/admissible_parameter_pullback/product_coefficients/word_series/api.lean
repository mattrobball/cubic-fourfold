module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series

public section

open scoped BigOperators

namespace HodgeAtoms

/-- Definitional formula for `evenProfileCoeff`. -/
theorem evenProfileCoeff_def {ι : Type*} [DecidableEq ι] (D : Finset ι) (pair : ι → ℂ)
    (Q : ι →₀ ℕ) :
    evenProfileCoeff D pair Q = ∏ d ∈ D, (pair d) ^ Q d / ((Q d).factorial : ℂ) := by
  unfold evenProfileCoeff
  rfl

end HodgeAtoms
