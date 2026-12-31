module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- Vanishing at one precision in the graded cone-bulk completion means that
every homogeneous component has zero class at that level of its quotient tower. -/
@[blueprint "cone_bulk_truncation_zero"]
def ConeBulkTruncationZero
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (n : ℕ) (x : coneBulkCompletedAlgebra data) : Prop :=
  let q := data.quotData
  ∀ w, (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) = 0


/-- A zero truncation has zero projection in each degree. -/
theorem coneBulkTruncationZero_component
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (n : ℕ) (x : coneBulkCompletedAlgebra data)
    (h : ConeBulkTruncationZero data n x) (w : ℤ) :
    (data.quotData.quotientTower w).limπ n
      (degreewiseCompletionComponent data.quotData x w) = 0 := by
  exact h w

/-- Vanishing in every degree implies zero truncation. -/
theorem coneBulkTruncationZero_of_components
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M]
    {GS : ℤ → Submodule R S} {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (n : ℕ) (x : coneBulkCompletedAlgebra data)
    (h : ∀ w, (data.quotData.quotientTower w).limπ n
      (degreewiseCompletionComponent data.quotData x w) = 0) :
    ConeBulkTruncationZero data n x := by
  exact h

end HodgeAtoms.BlowupCoefficientRings
