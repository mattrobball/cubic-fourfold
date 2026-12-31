module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_involutive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.lift_quotient_completion_map_involutive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_completion_map_public.coneBulkParityCompletionMap

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings


/-- The induced odd-coordinate parity map on the completed cone-bulk coefficient algebra is
involutive. -/
@[blueprint "cone_bulk_parity_completion_map_involutive"]
theorem coneBulkParityCompletionMap_involutive
    (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d) :
    Function.Involutive (coneBulkParityCompletionMap R d GPoly M degM wt data) := by
  rw [coneBulkParityCompletionMap_eq_lift R d GPoly M degM wt data]
  exact liftQuotientCompletionMap_conjugate_involutive
    data.quotData (fun _ _ => rfl) data.algebra_eq
    (coneBulkParityRawMap R d M)
    (coneBulkParityRawMap_preservesGrading R d GPoly M degM wt data)
    (coneBulkParityRawMap_preservesFiltration R d GPoly M degM wt data)
    (coneBulkParityRawMap_square R d M)

end HodgeAtoms
