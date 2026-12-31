module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity

@[expose] public section

namespace HodgeAtoms

theorem coneBulkParityRawMap_square
    (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (M : Type) [AddCommMonoid M] :
    (coneBulkParityRawMap R d M).comp (coneBulkParityRawMap R d M) = LinearMap.id := by
  rw [coneBulkParityRawMap_eq_lTensor R d M]
  rw [← LinearMap.lTensor_comp]
  have hSuper : (natBulkSuperParityMap R d).comp
      (natBulkSuperParityMap R d) = LinearMap.id := by
    apply LinearMap.ext
    intro b
    exact natConeBulkSuperParityMap_involutive R d b
  rw [hSuper]
  simp

end HodgeAtoms
