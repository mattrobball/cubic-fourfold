module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.filtration_mem_iff_forall_limπ_quotientData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.cone_bulk_coeff_vanishes_on_limπ
import HodgeAtoms.Blueprint.Attr

public section

open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Filtration form of the annihilation: if `x` lies in `F` at the
coefficient level of `(c, mb)`, then the cone-bulk coefficient of `e x`
vanishes. Uses the `quotientData`-typed filtration bridge so the limπ
hypotheses match `coneBulkCoefficient_eq_zero_of_forall_limπ` directly. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.cone_bulk_coeff_vanishes_on_filtration"]
theorem coneBulkCoefficient_eq_zero_of_mem_filtration
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
    (F : ℕ → Ideal A) (hstruct : IsActualConeBulkStructure data e grading 𝒜 F)
    (c : QW)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (x : A) (hx : x ∈ F (coneBulkCoefficientLevel wt c mb)) :
    coneBulkCoefficient data c mb (e x) = 0 := by
  have hF := (isActualConeBulkStructure_filtration_iff_quotientData data e
    grading 𝒜 F hstruct _ x).mp hx
  exact coneBulkCoefficient_eq_zero_of_forall_limπ data c mb (e x) hF

end HodgeAtoms
