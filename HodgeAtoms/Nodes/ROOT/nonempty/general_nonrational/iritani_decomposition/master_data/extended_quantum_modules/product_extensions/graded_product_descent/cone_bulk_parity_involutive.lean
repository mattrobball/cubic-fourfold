module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_completion_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension_public.coneBulkZAndParityInvolutions

public section

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

/-- The odd-coordinate parity map on the cone-and-bulk graded completion is an involution. -/
@[blueprint "cone_bulk_parity_involutive"]
theorem coneBulkParity_involutive
    (R : Type) [CommRing R]
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ (w : ℤ) (p : Polynomial R),
      p ∈ GPoly w → Polynomial.aeval (-Polynomial.X : Polynomial R) p ∈ GPoly w)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d) :
    Function.Involutive (coneBulkZAndParityInvolutions R d GPoly hGPoly M degM wt data).2 := by
  change Function.Involutive (coneBulkParityCompletionMap R d GPoly M degM wt data)
  exact coneBulkParityCompletionMap_involutive R d GPoly M degM wt data

end HodgeAtoms
