module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.ConeBulkEvenIndex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.ConeBulkOddIndex
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop

/-- The labels of the ordered monomials in the bulk coordinates: the exponents of the even
coordinates and the set of odd coordinates. -/
abbrev BulkIndex (d : {a : ℕ // 0 < a} → ℕ) : Type :=
  (ConeBulkEvenIndex d →₀ ℕ) × Finset (ConeBulkOddIndex d)











end HodgeAtoms.FormalLoop
