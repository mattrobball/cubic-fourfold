module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tower
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tower

public section

namespace HodgeAtoms.BigJAssembly

variable {r : Request}

theorem Tower.value_eq (a : Tower r) :
    Tower.value a =
    bigJFixed_towerFunctional r.free r.k₀ r.j a.ψ a.E a.u a.nil a.z a.test := by rfl

end HodgeAtoms.BigJAssembly
