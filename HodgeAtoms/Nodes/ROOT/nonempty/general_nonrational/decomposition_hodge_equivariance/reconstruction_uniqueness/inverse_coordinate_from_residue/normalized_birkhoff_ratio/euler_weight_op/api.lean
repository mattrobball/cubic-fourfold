module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op

public section

namespace HodgeAtoms

variable {D K : Type} [AddCommMonoid D] [LinearOrder K]
  (e : D →+ ℝ) (d : D) (m : K →₀ ℕ)

/-- Energy ignores the bulk monomial. -/
theorem eulerEnergyHom_apply : eulerEnergyHom e (d, m) = (e d : ℂ) := by rfl

/-- The Euler weight adds total bulk degree to energy. -/
theorem eulerWeightHom_apply :
    eulerWeightHom e (d, m) = (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ) := by rfl

end HodgeAtoms
