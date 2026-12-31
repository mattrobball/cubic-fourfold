module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_polynomial_evaluation

public section

open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms.BlowupCoefficientRings

/-- In an actual cone-bulk structure whose curve classes have positive weight with finitely many
classes below each bound, an element without constant term has powers tending to zero. -/
theorem IsActualConeBulkStructure.pow_tendsto
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β | wt β < B}.Finite) →
      ∀ x : A, coneBulkCoefficient data 0 (0, ∅) (e x) = 0 →
      ∀ m : ℕ, ∃ N, ∀ n ≥ N, x ^ n ∈ F m := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 F hG hpos hfinite x hx m
  obtain ⟨k, hk⟩ := finiteBulkEvaluationFiltration du laur M degM wt d data hpos hfinite (e x) hx m
  have h0 : x ^ k ∈ F m := by
    refine (isActualConeBulkStructure_filtration_iff data e grading 𝒜 F hG m (x ^ k)).mpr
      fun w => ?_
    rw [map_pow]
    exact coneBulkTruncationZero_component data m _ hk w
  refine ⟨k, fun n hn => ?_⟩
  rw [← Nat.sub_add_cancel hn, pow_add]
  exact (F m).mul_mem_left _ h0

end HodgeAtoms.BlowupCoefficientRings
