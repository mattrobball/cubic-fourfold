module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_polynomial_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.controlled_cone_bulk_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_closed


public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Classical
open scoped TensorProduct

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}

attribute [local irreducible] degreewiseBulkCoordinateCompletion

private theorem aux_scal
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
      (e : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
        (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
        coneBulkCompletedAlgebra dataτ)
      (hσcan : ∀ p, σ (degreewiseCompletionCanonicalMap data.quotData p) = e p)
      (he : ∀ x : laur.carrier,
        ∃ p : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
            (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
              ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)),
          laurentConeBulkScalar du laur M degM wt d data x =
            degreewiseCompletionCanonicalMap data.quotData p ∧
          e p = laurentConeBulkScalar du laur M degM wt dτ dataτ x),
      ∀ x, σ (laurentConeBulkScalar du laur M degM wt d data x) =
        laurentConeBulkScalar du laur M degM wt dτ dataτ x := by
  intro σ e hσcan he x
  obtain ⟨p, hsrc, he'⟩ := he x
  exact (congrArg σ hsrc).trans ((hσcan p).trans he')

private theorem aux_curve
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
      (e : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
        (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
        coneBulkCompletedAlgebra dataτ)
      (hσcan : ∀ p, σ (degreewiseCompletionCanonicalMap data.quotData p) = e p)
      (he : ∀ β : M,
        ∃ p : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
            (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
              ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)),
          (laurentConeBulkGenerators du laur M degM wt d data).2.2.1 β =
            degreewiseCompletionCanonicalMap data.quotData p ∧
          e p = (laurentConeBulkGenerators du laur M degM wt dτ dataτ).2.2.1 β),
      ∀ β, σ ((laurentConeBulkGenerators du laur M degM wt d data).2.2.1 β) =
        (laurentConeBulkGenerators du laur M degM wt dτ dataτ).2.2.1 β := by
  intro σ e hσcan he β
  obtain ⟨p, hsrc, he'⟩ := he β
  exact (congrArg σ hsrc).trans ((hσcan p).trans he')

private theorem aux_bulk
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (y : Pos → coneBulkCompletedAlgebra dataτ)
      (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
      (e : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
        (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
        coneBulkCompletedAlgebra dataτ)
      (hσcan : ∀ p, σ (degreewiseCompletionCanonicalMap data.quotData p) = e p)
      (he : ∀ a,
        ∃ p : (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
            (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
              ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)),
          (laurentConeBulkGenerators du laur M degM wt d data).2.2.2 a =
            degreewiseCompletionCanonicalMap data.quotData p ∧
          e p = y a),
      ∀ a, σ ((laurentConeBulkGenerators du laur M degM wt d data).2.2.2 a) = y a := by
  intro y σ e hσcan he a
  obtain ⟨p, hsrc, he'⟩ := he a
  exact (congrArg σ hsrc).trans ((hσcan p).trans he')

/-- Continuous evaluation of finitely many bulk variables in the augmentation
ideal of a second graded completion with the same Laurent and curve data. -/
@[blueprint "finite_bulk_substitution_extension"]
theorem finiteBulkSubstitutionExtension
    (du : ℤ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (hpos : ∀ β, β ≠ 0 → 0 < wt β)
    (hfinite : ∀ B : ℝ, {β | wt β < B}.Finite)
    (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt dτ) :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ))
    (P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ))
    (F : ℕ → Ideal (coneBulkCompletedAlgebra dataτ))
    (hG : IsActualConeBulkStructure dataτ AlgEquiv.refl G P F)
    (coords : Finset Pos) (y : Pos → coneBulkCompletedAlgebra dataτ)
    (hsupp : (Function.support y).Finite)
    (hdeg : ∀ a, y a ∈ G (2 - (d a : ℤ), (d a : ZMod 2)))
    (hzero : ∀ a, coneBulkCoefficient dataτ 0 (0, ∅) (y a) = 0)
    (hmem : ∀ a, y a ∈ finiteConeBulkCompletion dataτ coords),
    let sourceGenerators := laurentConeBulkGenerators du laur M degM wt d data
    let targetGenerators := laurentConeBulkGenerators du laur M degM wt dτ dataτ
    ∃ σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ,
      (∀ x, σ (laurentConeBulkScalar du laur M degM wt d data x) =
        laurentConeBulkScalar du laur M degM wt dτ dataτ x) ∧
      (∀ β : M, σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β) ∧
      (∀ a, σ (sourceGenerators.2.2.2 a) = y a) ∧
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x →
        ConeBulkTruncationZero dataτ n (σ x)) ∧
      ∀ x : coneBulkCompletedAlgebra data, σ x ∈ finiteConeBulkCompletion dataτ coords := by
  intro G P F hG coords y hsupp hdeg hzero hmem
  letI := laur.commRing
  letI := laur.algebra
  obtain ⟨e, he_scal, he_curve, he_bulk, he_deg, he_filt, he_range⟩ :=
    finiteBulkPolynomialEvaluation du laur M degM wt hpos hfinite d dτ data dataτ
      G P F hG coords y hsupp hdeg hzero hmem
  obtain ⟨σ, hσcan, hσfilt, hσmem⟩ :=
    controlledConeBulkLift data dataτ e he_deg he_filt
      (finiteConeBulkCompletion dataτ coords)
      (fun z hz => finiteConeBulkCompletion_of_coefficients dataτ coords z hz)
      he_range
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · exact aux_scal du laur M degM wt d dτ data dataτ σ e hσcan
      (fun x => Exists.imp (fun _ hp => hp.2) (he_scal x))
  · exact aux_curve du laur M degM wt d dτ data dataτ σ e hσcan
      (fun β => Exists.imp (fun _ hp => hp.2) (he_curve β))
  · exact aux_bulk du laur M degM wt d dτ data dataτ y σ e hσcan
      (fun a => Exists.imp (fun _ hp => hp.2) (he_bulk a))
  · intro n
    obtain ⟨m, hm⟩ := hσfilt n
    refine ⟨m, ?_⟩
    intro x hx
    exact hm x hx
  · intro x
    convert hσmem x using 1

end HodgeAtoms
