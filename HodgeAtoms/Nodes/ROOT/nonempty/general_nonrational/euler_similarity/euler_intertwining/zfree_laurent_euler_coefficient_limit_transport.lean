module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.zfree_laurent_euler_closure_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.degreewise_limit_in_mem_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- Transport step for `zfree_laurent_euler_zero`: over variable cone-bulk
completion data for the blowup Laurent scalars, if a continuous Leibniz
operator `D` on the first of two equal algebras kills the coordinates that
`LaurentConeBulkCoordinatesOn` identifies with the native generators, then
`D` kills every element whose coefficient limit is `z`-free. -/
@[blueprint "zfree_laurent_euler_coefficient_limit_transport"]
theorem zfree_laurent_euler_coefficient_limit_transport
    (r : ℤ) {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance (blowupLaurent ℂ r).1
      inferInstance inferInstance
      (blowupLaurent ℂ r).2.2.2.1 C inferInstance degC wt d)
    {A : AlgCat.{0} ℂ} (h : A = coneBulkCompletedAlgebra data)
    [τA : TopologicalSpace A]
    (z a : A) (Q : C → A) (b : {k : ℕ // 0 < k} → A)
    (hc : LaurentConeBulkCoordinatesOn (if Even r then (-2 : ℤ) else -1)
      (blowupLaurent ℂ r) C degC wt d data A τA z a Q b)
    (D : A →ₗ[ℂ] A) (hDcont : Continuous D)
    (hDmul : ∀ x y : A, D (x * y) = D x * y + x * D y)
    (hDa : D a = 0) (hDQ : ∀ c : C, D (Q c) = 0) (hDb : ∀ k, D (b k) = 0)
    (y : A)
    (hy : IsConeBulkCoefficientLimit data (CategoryTheory.eqToIso h).toAlgEquiv
      (blowupLaurentZFree ℂ r) y) :
    D y = 0 := by
  letI : TopologicalSpace (coneBulkCompletedAlgebra data) :=
    degreewiseCompletionTopology data.quotData
  haveI : T2Space (coneBulkCompletedAlgebra data) :=
    (degreewiseCompletionDenseRange data.quotData).1
  haveI hT1 : T1Space (coneBulkCompletedAlgebra data) := inferInstance
  have hτ : HEq τA (degreewiseCompletionTopology data.quotData) := hc.2.1
  have ha : HEq a (degreewiseCompletionCanonicalMap data.quotData
      ((((blowupLaurent ℂ r).presentation.polynomialMap
          (LaurentPolynomial.T 1)) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : NatBulkSuperPolynomialAlgebra ℂ d))) :=
    hc.2.2.2.1.trans (heq_of_eq
      (laurentConeBulkGenerators_z_a (if Even r then (-2 : ℤ) else -1)
        (blowupLaurent ℂ r) C degC wt d data).2)
  have hQ : HEq Q (fun c => degreewiseCompletionCanonicalMap data.quotData
      ((((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
        (1 : NatBulkSuperPolynomialAlgebra ℂ d)))) :=
    hc.2.2.2.2.1.trans (heq_of_eq (funext fun c =>
      laurentConeBulkGenerators_curve (if Even r then (-2 : ℤ) else -1)
        (blowupLaurent ℂ r) C degC wt d data c))
  have hb : HEq b (fun k => degreewiseCompletionCanonicalMap data.quotData
      ((((1 : (blowupLaurent ℂ r).1) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k))) :=
    hc.2.2.2.2.2.trans (heq_of_eq (funext fun k =>
      laurentConeBulkGenerators_bulk (if Even r then (-2 : ℤ) else -1)
        (blowupLaurent ℂ r) C degC wt d data k))
  have hlim := (isConeBulkCoefficientLimit_iff_degreewiseLimitIn data _ _ y).mp hy
  have hclosure := degreewiseLimitIn_mem_closure data.quotData _ _ hlim
  exact @apply_eq_zero_of_heq_mem_closure_image r C _ d A
    (coneBulkCompletedAlgebra data) h τA
    (degreewiseCompletionTopology data.quotData) hT1
    (degreewiseCompletionCanonicalMap data.quotData) D hDcont hDmul a Q b
    hDa hDQ hDb hτ ha hQ hb y hclosure

end HodgeAtoms.BlowupCoefficientRings
