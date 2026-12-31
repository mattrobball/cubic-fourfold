module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.algCatEqTransportLinearMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

/-- The odd-coordinate parity map induced on the completed cone-bulk coefficient algebra. -/
noncomputable def coneBulkParityCompletionMap
    (R : Type) [CommRing R] (d : PNat → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d) :
    data.algebra →ₗ[R] data.algebra := by
  exact algCatEqTransportLinearMap data.algebra_eq
    (liftQuotientCompletionMap data.quotData (fun _ _ => rfl)
      (coneBulkParityRawMap R d M)
      (coneBulkParityRawMap_preservesGrading R d GPoly M degM wt data)
      (coneBulkParityRawMap_preservesFiltration R d GPoly M degM wt data))

/-- The completed parity map is the lift of the native raw parity map. -/
theorem coneBulkParityCompletionMap_eq_lift
    (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d) :
    coneBulkParityCompletionMap R d GPoly M degM wt data =
      let qdata := data.quotData
      let hA_eq : data.algebra = degreewiseBulkCoordinateCompletion qdata :=
        data.algebra_eq
      algCatEqTransportLinearMap hA_eq
        (liftQuotientCompletionMap qdata (fun _ _ => rfl)
          (coneBulkParityRawMap R d M)
          (coneBulkParityRawMap_preservesGrading R d GPoly M degM wt data)
          (coneBulkParityRawMap_preservesFiltration R d GPoly M degM wt data)) := by
  rfl

end HodgeAtoms
