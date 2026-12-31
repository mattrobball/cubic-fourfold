module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

/-!
An element of the cone-bulk completion over a graded Laurent completion is determined by the scalar
coefficients of its curve and bulk coefficients.
-/

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Two elements of a cone-bulk completion are equal when all scalar coefficients of all their
curve and bulk coefficients agree, if the scalar coefficients separate the ground ring. -/
theorem coneBulk_eq_of_coefficients {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) (coeffS : ℕ → ℤ → S →ₗ[ℂ] ℂ)
    (hsep : ∀ x y : S, (∀ z k, coeffS z k x = coeffS z k y) → x = y)
    (x y : coneBulkCompletedAlgebra data)
    (h : ∀ β ν z k, coeffS z k (coneBulkCoefficient data β ν x) =
      coeffS z k (coneBulkCoefficient data β ν y)) : x = y := by
  refine sub_eq_zero.1 (coneBulkCoefficient_separation data (x - y) fun β ν => ?_)
  rw [map_sub, hsep _ _ (h β ν), sub_self]

/-- The scalar coefficients separate the elements of a graded Laurent completion. -/
theorem laurent_eq_of_coefficient {degA : ℤ} (laur : LaurentGradedCompletionData ℂ 2 degA) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ x y : laur.carrier, (∀ z k, laur.presentation.coefficient z k x =
      laur.presentation.coefficient z k y) → x = y := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  intro x y h
  refine sub_eq_zero.1 (laur.presentation.eq_zero_of_coefficient _ fun z k => ?_)
  rw [map_sub, h, sub_self]

/-- Two elements of the cone-bulk completion over a graded Laurent completion are equal when all
scalar coefficients of all their curve and bulk coefficients agree. -/
theorem coneBulk_eq_of_laurentCoefficient {degA : ℤ} (laur : LaurentGradedCompletionData ℂ 2 degA)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      (x y : coneBulkCompletedAlgebra data),
      (∀ β ν z k, laur.presentation.coefficient z k (coneBulkCoefficient data β ν x) =
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν y)) → x = y := by
  letI : CommRing laur.carrier := laur.commRing
  letI : Algebra ℂ laur.carrier := laur.algebra
  exact fun data => coneBulk_eq_of_coefficients data _ (laurent_eq_of_coefficient laur)

end HodgeAtoms.BlowupCoefficientRings
