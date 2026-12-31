module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped TensorProduct DirectSum Classical

/-- Unfolding characterization of `HasBulkSeries`: `x` lies in `finiteConeBulkCompletion` on the
selected coordinates and its Laurent-bulk coefficients match `u` with `m = 0` and `stride ∣ k`. -/
theorem hasBulkSeries_iff {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {K : Type} [Fintype K] (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
    (u : M → (K →₀ ℕ) → ℤ → ℂ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ x : coneBulkCompletedAlgebra data,
      HasBulkSeries laur data τIndex stride u x ↔
        (x ∈ finiteConeBulkCompletion data (Finset.univ.map τIndex) ∧
          ∀ (β : M) (n : K →₀ ℕ) (m : ℕ) (k : ℤ), (∀ j, Odd (d (τIndex j)) → n j ≤ 1) →
            laur.presentation.coefficient m k (coneBulkCoefficient data β
                ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (d j)),
                  (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (d j))) x) =
              if m = 0 ∧ stride ∣ k then u β n (k / stride) else 0) := by
  let := laur.commRing
  let := laur.algebra
  intro x
  rfl

end HodgeAtoms
