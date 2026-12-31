module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero

public noncomputable section

namespace HodgeAtoms.BigJAssembly

variable {r : Request}

/-- The ordered integral data for a tuple, using the central integral when there are no arms and the product diagonal otherwise. -/
def TupleData (t : r.T) (a : Tower r) : Prop :=
  if r.n = 0 then ZeroInputs a (r.ev t) else TupleInputs a (r.ev t)

end HodgeAtoms.BigJAssembly
