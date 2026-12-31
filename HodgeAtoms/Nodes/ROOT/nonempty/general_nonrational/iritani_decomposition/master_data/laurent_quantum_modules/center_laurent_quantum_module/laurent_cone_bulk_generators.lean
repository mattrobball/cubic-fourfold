module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The images of `z`, the Laurent variable `a`, the curve monomials and the bulk coordinates
in the degreewise completion over the graded Laurent scalars. -/
@[blueprint "laurent_cone_bulk_generators"]
noncomputable def laurentConeBulkGenerators
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    let S : AlgCat ℂ := degreewiseBulkCoordinateCompletion data.quotData
    S × S × (C → S) × ({k : ℕ // 0 < k} → S) :=
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let B : Type := TensorProduct ℂ (MvPolynomial E ℂ) (ExteriorAlgebra ℂ (O →₀ ℂ))
  let mono (s : laur.1) (m : AddMonoidAlgebra ℂ C) (b : B) :=
    degreewiseCompletionCanonicalMap data.quotData ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b)
  let ιL := laur.2.2.2.2.1.2.1
  (mono (ιL (LaurentPolynomial.C Polynomial.X)) 1 1,
    mono (ιL (LaurentPolynomial.T 1)) 1 1,
    fun c => mono 1 (AddMonoidAlgebra.single c 1) 1,
    fun k => mono 1 1 (natBulkGenerator ℂ d k))

end HodgeAtoms
