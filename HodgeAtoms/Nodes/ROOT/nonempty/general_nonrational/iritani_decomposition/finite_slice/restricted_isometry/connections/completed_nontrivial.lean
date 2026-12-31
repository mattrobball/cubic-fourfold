module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit

/-!
The completed cone-bulk ring is not zero.
-/

public section

open scoped TensorProduct

set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The completed cone-bulk ring is not zero. -/
theorem finiteSlice_completed_nontrivial
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {n : ℕ // 0 < n} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ), A = coneBulkCompletedAlgebra data → Nontrivial A := by
  classical
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro A m
  subst m
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun x => laur.presentation.coefficient 0 0
    (coneBulkCoefficient data 0 (0, ∅) x)) h
  rw [coneBulkCoefficient_one_eq_ite, ite_eq_left ⟨rfl, rfl⟩, laurentCoefficient_one,
    ite_eq_left ⟨rfl, rfl⟩, map_zero, map_zero] at h1
  exact one_ne_zero h1

end HodgeAtoms
