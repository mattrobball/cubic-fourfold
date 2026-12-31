module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Algebra.Notation.Pi.Defs

public noncomputable section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

/-- Write a family in powers of `t_Z = 𝔮^(-1/(r-1))` in powers of the master variable
`𝔮^(-1/𝔰)`, after multiplying by the given power of that variable. -/
@[blueprint "center_ramified_reindex"]
def centerRamifiedReindex {L V : Type*} [Zero V] (r : ℕ) (hr : 2 ≤ r) (shift : ℤ)
    (f : L × ℤ → V) : L × ℤ → V :=
  Function.extend (fun x : L × ℤ => (x.1, shift +
    (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * x.2)) f 0


end HodgeAtoms
