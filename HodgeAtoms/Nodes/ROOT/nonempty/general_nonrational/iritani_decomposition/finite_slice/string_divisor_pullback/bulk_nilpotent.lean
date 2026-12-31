module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.nilpotent_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.bulk_generator

public section

namespace HodgeAtoms
open BlowupCoefficientRings
open scoped TensorProduct Classical

/-- Finite complex linear combinations of the canonical bulk coordinates are
topologically nilpotent in the actual cone-bulk filtration. -/
theorem pow_tendsto_bulkLinear
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] {K : Type} [Fintype K] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β | wt β < B}.Finite) →
      ∀ b : {a : ℕ // 0 < a} → A,
      (∀ k, e (b k) = degreewiseCompletionCanonicalMap data.quotData
        (((1 : laur.carrier) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ M)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) →
      ∀ (j : K → {a : ℕ // 0 < a}) (c : K → ℂ) (m : ℕ),
        ∃ N, ∀ n ≥ N, (∑ i, c i • b (j i)) ^ n ∈ F m := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 F hG hpos hfin b hb j c
  have hzero (k : {a : ℕ // 0 < a}) :
      coneBulkCoefficient data 0 (0, ∅) (e (b k)) = 0 := by
    rw [hb k]
    have h := retainedCoefficient_natBulkGenerator data (fun i : Empty => i.elim)
      (fun i => i.elim) (fun i => i.elim) k 0 0
    simpa only [Finsupp.mapDomain_zero, IsEmpty.exists_iff, and_false, if_false] using h
  refine IsActualConeBulkStructure.pow_tendsto laur data e grading 𝒜 F hG hpos hfin
    (∑ i, c i • b (j i)) ?_
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, map_smul, hzero, smul_zero]

end HodgeAtoms
