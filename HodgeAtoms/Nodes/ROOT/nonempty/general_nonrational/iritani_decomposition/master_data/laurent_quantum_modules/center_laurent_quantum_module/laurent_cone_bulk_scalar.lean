module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The map sending a graded Laurent scalar `f` to the image of `(f ⊗ 1) ⊗ 1` in the degreewise
completion. -/
@[blueprint "laurent_cone_bulk_scalar"]
noncomputable def laurentConeBulkScalar
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    laur.1 → (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) :=
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let B : Type := TensorProduct ℂ (MvPolynomial E ℂ) (ExteriorAlgebra ℂ (O →₀ ℂ))
  fun f => degreewiseCompletionCanonicalMap data.quotData
    ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : B))

end HodgeAtoms
