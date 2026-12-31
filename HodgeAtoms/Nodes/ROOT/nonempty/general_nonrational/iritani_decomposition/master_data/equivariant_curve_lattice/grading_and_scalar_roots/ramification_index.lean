module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Int.Parity

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- Iritani's ramification index for the integer codimension `r ≥ 2` already fixed
in the blowup setup. Both branch expressions are nonnegative integers; their natural
values have the stated integer casts by `Int.toNat_of_nonneg`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index"]
def ramificationIndex (r : ℤ) (hr : 2 ≤ r) : ℕ :=
  if Even r then
    (⟨(r - 1).toNat, Int.toNat_of_nonneg (by omega)⟩ :
      {n : ℕ // (n : ℤ) = r - 1}).val
  else
    (⟨(2 * (r - 1)).toNat, Int.toNat_of_nonneg (by omega)⟩ :
      {n : ℕ // (n : ℤ) = 2 * (r - 1)}).val

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

#print axioms HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.ramificationIndex
