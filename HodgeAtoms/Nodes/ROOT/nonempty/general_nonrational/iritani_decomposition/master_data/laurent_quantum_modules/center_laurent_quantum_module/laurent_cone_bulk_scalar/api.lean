module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar

/-! API for `laurentConeBulkScalar`: the scalar image is the canonical image of its pure
tensor. -/

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The scalar image of a Laurent coefficient `f` is the canonical image of `(f ⊗ 1) ⊗ 1`. -/
@[blueprint "HodgeAtoms.laurentConeBulkScalar_apply"]
theorem laurentConeBulkScalar_apply
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) (f : laur.1) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    laurentConeBulkScalar degA laur C degC wt d data f =
      degreewiseCompletionCanonicalMap data.quotData
        ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) := by
  unfold laurentConeBulkScalar
  with_reducible rfl

end HodgeAtoms
