module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.presented_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.bulk_generator_limit

public section

open CategoryTheory

namespace HodgeAtoms.BlowupCoefficientRings

/-- Presented bulk coordinates of an actual cone-bulk completion are degreewise coefficient
limits for any scalar submodule containing one. -/
theorem isConeBulkCoefficientLimit_bulk_of_coordinates
    {degA : ℤ} (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    (A : AlgCat.{0} ℂ)
    (hA : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d data)
    (τ : TopologicalSpace A) (z a : A) (Q : C → A) (b : {k : ℕ // 0 < k} → A)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (S₀ : Submodule ℂ laur.1), (1 : laur.1) ∈ S₀ →
    ∀ k : {a : ℕ // 0 < a},
      IsConeBulkCoefficientLimit data (eqToIso hA).toAlgEquiv S₀ (b k) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro S₀ h1 k
  exact isConeBulkCoefficientLimit_natBulkGenerator data
    (eqToIso hA).toAlgEquiv S₀ h1 k (b k)
    ((LaurentConeBulkCoordinatesOn.curve_and_bulk hA hcoords).2 k)

end HodgeAtoms.BlowupCoefficientRings

