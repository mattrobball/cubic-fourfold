module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The actual ramification index is positive for a blowup codimension of at least two. -/
@[blueprint "HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.ramificationIndex_pos"]
theorem ramificationIndex_pos (r : ℤ) (hr : 2 ≤ r) : 0 < ramificationIndex r hr := by
  rw [ramificationIndex.eq_def]
  split <;> exact Int.pos_iff_toNat_pos.mp (by omega)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
