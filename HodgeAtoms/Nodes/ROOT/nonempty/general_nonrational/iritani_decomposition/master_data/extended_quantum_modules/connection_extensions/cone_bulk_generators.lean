module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion

public section

open scoped TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

/-- The canonical polynomial generator z in the cone completion. -/
noncomputable def coneBulkZGenerator
    (R : Type) [CommRing R]
    (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) M degM wt d) :
    degreewiseBulkCoordinateCompletion data.quotData :=
  degreewiseCompletionCanonicalMap data.quotData
    ((Polynomial.X ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] 1)

/-- The canonical curve monomial Q^c in the cone completion. -/
noncomputable def coneBulkQGenerator
    (R : Type) [CommRing R]
    (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) M degM wt d)
    (c : M) :
    degreewiseBulkCoordinateCompletion data.quotData :=
  degreewiseCompletionCanonicalMap data.quotData
    (((1 : Polynomial R) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1)

/-- The canonical bulk coordinate generator b_i in the cone completion. -/
noncomputable def coneBulkBGenerator
    (R : Type) [CommRing R]
    (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) M degM wt d)
    (i : {a : ℕ // 0 < a}) :
    degreewiseBulkCoordinateCompletion data.quotData :=
  degreewiseCompletionCanonicalMap data.quotData
    (((1 : Polynomial R) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
      natBulkGenerator R d i)

end HodgeAtoms
