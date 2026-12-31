module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero.api

public noncomputable section

namespace HodgeAtoms.BigJAssembly

variable {r : Request}

theorem tupleData_iff (t : r.T) (a : Tower r) :
    TupleData t a ↔
  if r.n = 0 then ZeroInputs a (r.ev t) else TupleInputs a (r.ev t) := by rfl

/-- The full matching cycle evaluates to the descendant sum attached to the tuple. -/
theorem tupleValue (t : r.T) (a : Tower r) (inputs : TupleData t a) :
    a.value a.V = ∑ᶠ w, r.ev t w := by
  rw [tupleData_iff] at inputs
  split at inputs
  · exact zeroValue t a inputs
  · exact positiveValue t a inputs

end HodgeAtoms.BigJAssembly
