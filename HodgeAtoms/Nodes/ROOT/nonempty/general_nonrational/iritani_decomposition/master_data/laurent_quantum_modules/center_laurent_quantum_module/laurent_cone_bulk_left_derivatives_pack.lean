module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Package already-built continuous twisted left bulk derivatives together with their
five coordinate laws into the existential conclusion of
`laurentConeBulkLeftDerivatives_exists`. No construction: only `Exists.intro`. -/
@[blueprint "laurent_cone_bulk_left_derivatives_pack"]
theorem laurentConeBulkLeftDerivatives_pack
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (σ : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₐ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ))
    (L : {k : ℕ // 0 < k} →
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₗ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ))
    (hcont : ∀ k, @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) (L k))
    (hrule : ∀ k f g, L k (f * g) =
      L k f * g + (if Odd (d k) then σ f else f) * L k g)
    (hc : (∀ k, L k (laurentConeBulkGenerators degA laur C degC wt d data).1 = 0) ∧
      (∀ k, L k (laurentConeBulkGenerators degA laur C degC wt d data).2.1 = 0) ∧
      (∀ k c, L k
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) = 0) ∧
      (∀ k l, L k
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 l) =
        if k = l then 1 else 0) ∧
      (∀ k (f : laur.1), L k
          (laurentConeBulkScalar degA laur C degC wt d data f) = 0)) :
    ∃ bulkDerivative : {k : ℕ // 0 < k} →
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) →ₗ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ),
      (∀ k, @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) (bulkDerivative k)) ∧
      (∀ k f g, bulkDerivative k (f * g) =
        bulkDerivative k f * g + (if Odd (d k) then σ f else f) * bulkDerivative k g) ∧
      (∀ k, bulkDerivative k (laurentConeBulkGenerators degA laur C degC wt d data).1 = 0) ∧
      (∀ k, bulkDerivative k (laurentConeBulkGenerators degA laur C degC wt d data).2.1 = 0) ∧
      (∀ k c, bulkDerivative k
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.1 c) = 0) ∧
      (∀ k l, bulkDerivative k
          ((laurentConeBulkGenerators degA laur C degC wt d data).2.2.2 l) =
        if k = l then 1 else 0) ∧
      (∀ k (f : laur.1), bulkDerivative k
          (laurentConeBulkScalar degA laur C degC wt d data f) = 0) :=
  ⟨L, hcont, hrule, hc⟩

end HodgeAtoms
