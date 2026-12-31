module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.cone_bulk_coeff_eq_levelLift_quotientData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
import HodgeAtoms.Blueprint.Attr

public section

open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Abstracted over the completed element `y`: if every degree component of `y`
vanishes at the coefficient level, then the cone-bulk coefficient is zero.
Uses the `quotientData`-typed bridge so the abstract level-lift zero lemma
applies without unifying through nested projections. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.cone_bulk_coeff_vanishes_on_limπ"]
theorem coneBulkCoefficient_eq_zero_of_forall_limπ
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (c : QW)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (y : coneBulkCompletedAlgebra data)
    (hy : ∀ w : ℤ,
      (data.quotientData.quotientTower w).limπ (coneBulkCoefficientLevel wt c mb)
        (degreewiseCompletionComponent data.quotientData y w) = 0) :
    coneBulkCoefficient data c mb y = 0 := by
  rw [coneBulkCoefficient_eq_levelLift_quotientData data c mb y]
  exact degreewiseCompletionLevelLift_eq_zero_of_forall_limπ
    data.quotientData
    (coneTensorCoefficient (R := ℂ) (S := S₀) d c mb)
    (coneTensorCoefficient_eq_zero_of_mem data c mb) y hy

end HodgeAtoms
