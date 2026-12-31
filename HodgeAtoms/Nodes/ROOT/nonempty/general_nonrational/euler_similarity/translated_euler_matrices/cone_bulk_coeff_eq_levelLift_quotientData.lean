module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Blueprint.Attr

public section

open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Bridge: `coneBulkCoefficient_eq_levelLift` restated with `data.quotientData`
in the level-lift side, so callers can apply abstract level-lift lemmas without
unifying through the nested `data.quotData` projection. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.cone_bulk_coeff_eq_levelLift_quotientData"]
theorem coneBulkCoefficient_eq_levelLift_quotientData
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (c : QW)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (y : coneBulkCompletedAlgebra data) :
    coneBulkCoefficient data c mb y =
      degreewiseCompletionLevelLift data.quotientData
        (coneBulkCoefficientLevel wt c mb)
        (coneTensorCoefficient (R := ℂ) (S := S₀) d c mb)
        (coneTensorCoefficient_eq_zero_of_mem data c mb) y := by
  with_reducible exact coneBulkCoefficient_eq_levelLift data c mb y

end HodgeAtoms
