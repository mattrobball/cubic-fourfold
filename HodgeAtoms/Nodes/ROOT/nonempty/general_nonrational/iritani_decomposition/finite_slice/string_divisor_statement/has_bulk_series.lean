module

public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped TensorProduct DirectSum Classical

/-- An element `x` of a cone-and-bulk completion over graded Laurent series has the coefficients
of the power series `u` in the finitely many bulk coordinates `b_(τIndex j)`: no other bulk
coordinate occurs in `x`, and the coefficient of `z^m a^k q^β b^n` is `u β n (k / stride)` when
`m = 0` and `stride` divides `k`, and zero otherwise. Only exponents `n` in which each odd
coordinate occurs at most once are considered. -/
def HasBulkSeries {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {K : Type} [Fintype K] (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
    (u : M → (K →₀ ℕ) → ℤ → ℂ) :
    letI := laur.commRing
    letI := laur.algebra
    coneBulkCompletedAlgebra data → Prop :=
  letI := laur.commRing
  letI := laur.algebra
  fun x => x ∈ finiteConeBulkCompletion data (Finset.univ.map τIndex) ∧
    ∀ (β : M) (n : K →₀ ℕ) (m : ℕ) (k : ℤ), (∀ j, Odd (d (τIndex j)) → n j ≤ 1) →
      laur.presentation.coefficient m k (coneBulkCoefficient data β
          ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (d j)),
            (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (d j))) x) =
        if m = 0 ∧ stride ∣ k then u β n (k / stride) else 0

end HodgeAtoms
