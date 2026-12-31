module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_basis_dbc
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_basis_dbc

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The parity label of a homogeneous basis index is true exactly when its
degree is odd. -/
theorem basisOdd_apply {N : ℕ} (degree : Fin N → ℕ) (i : Fin N) :
    basisOdd degree i = decide (degree i % 2 = 1) := by rw [basisOdd.eq_def]

end HodgeAtoms
