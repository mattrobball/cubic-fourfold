module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_z_euler_raw_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_z_euler_raw_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap

public section

open scoped TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

@[blueprint "HodgeAtoms.coneBulkZEulerCompletionMap"]
noncomputable def coneBulkZEulerCompletionMap
    (R : Type) [CommRing R] (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) M degM wt d)
    (hdata : data = coneBulkGradedCompletion R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2) M degM wt hwt d) :
    degreewiseBulkCoordinateCompletion data.quotData →ₗ[R]
      degreewiseBulkCoordinateCompletion data.quotData :=
  HodgeAtoms.liftQuotientCompletionMap _ (fun _ _ => rfl)
    (coneBulkZEulerRaw R M d)
    (coneBulkZEulerRaw_grading R M degM wt hwt d data hdata)
    (coneBulkZEulerRaw_filtration R M degM wt hwt d data hdata)

end HodgeAtoms
