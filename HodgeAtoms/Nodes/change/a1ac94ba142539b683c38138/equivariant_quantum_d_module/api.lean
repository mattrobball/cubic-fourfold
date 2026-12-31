module

public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module

public section
namespace HodgeAtoms

/-- Recover the ordinary basis index and power of lambda from a positive bulk label. -/
theorem equivariantBulkIndex_def (L : ℕ) (a : {a : ℕ // 0 < a}) :
    equivariantBulkIndex L a = (Fin.ofNat (L + 1) (a.1 - 1), (a.1 - 1) / (L + 1)) := by
  rfl

end HodgeAtoms
