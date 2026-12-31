module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Init.Data.Int.DivMod.Basic

public noncomputable section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms


/-- The power of `𝔮^(-1/𝔰)` in the branch constant `q_j`, namely `𝔰 r / (2 (r - 1))`. -/
def centerAmplitudePower (r : ℕ) (hr : 2 ≤ r) : ℤ :=
  ((r : ℤ) * (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)) / (2 * ((r : ℤ) - 1))

end HodgeAtoms
