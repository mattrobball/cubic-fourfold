module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.monomial_facts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.term_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.graded_series_realization

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option cleanup.letToHave false

/-- The Laurent scalar `a^k` lies in the grading component of degree `k * du`. -/
theorem laurentT_mem_grading {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    (k : ℤ) :
    letI := laur.commRing
    letI := laur.algebra
    laur.presentation.polynomialMap (LaurentPolynomial.T k) ∈ laur.grading (k * du) := by
  letI := laur.commRing
  letI := laur.algebra
  have hT : ∀ (k' : ℤ) (jj : ℕ),
      ((LaurentPolynomial.T k : LaurentPolynomial (Polynomial ℂ)).coeff k').coeff jj ≠ 0 →
        (jj : ℤ) * 2 + k' * du = k * du := by
    intro k' jj h
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
    split_ifs at h with hk
    · rw [Polynomial.coeff_one] at h
      split_ifs at h with hjj
      · subst hjj; subst hk; simp
      · exact absurd rfl h
    · exact absurd (Polynomial.coeff_zero jj) h
  have h := laur.presentation.polynomialMap_eq (k * du)
    ⟨LaurentPolynomial.T k, hT⟩
  rw [h]
  exact SetLike.coe_mem _

/-- If the coefficient image of a curve monomial is the canonical monomial of a curve class of
finite weight sublevels, then only finitely many curve classes leave any filtration step. -/
theorem curveCoefficient_not_mem_finite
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
      ∀ (Y : SmoothProjectiveComplexVariety)
        (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E)
        (L : ℕ)
        (φ : Module.Basis (Fin (L + 1)) ℚ
          (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
        (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
        (hunit : φ 0 = DirectSum.of _ 0
          (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
        (Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* A)
        (κ : effectiveNumericalCurveClasses Y.over.hom → M)
        (ν : effectiveNumericalCurveClasses Y.over.hom → ℤ)
        (_hFc : ∀ c, Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) =
          e.symm (degreewiseCompletionCanonicalMap data.quotData
            ((laur.presentation.polynomialMap (LaurentPolynomial.T (ν c)) ⊗ₜ[ℂ]
              AddMonoidAlgebra.single (κ c) (1 : ℂ)) ⊗ₜ[ℂ] 1)))
        (_hfinite : ∀ B : ℝ, {c | wt (κ c) < B}.Finite) (m : ℕ),
      ({c | Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∉ F m}.Finite) := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 F hG Y E hE L φ deg hφ hunit Fc κ ν hFc hfinite m
  refine (hfinite (((m + 1 : ℕ) : ℝ))).subset fun c hc => ?_
  by_contra hlt
  apply hc
  rw [hFc c]
  exact canonicalMonomial_mem_filtration data e grading 𝒜 F hG
    (laur.presentation.polynomialMap (LaurentPolynomial.T (ν c))) (ν c * du)
    (laurentT_mem_grading laur (ν c)) (κ c) m (le_of_not_gt hlt)

/-- The finiteness hypothesis on the terms of the structure constants follows from homogeneity
of the curve monomials and finiteness of the curve classes outside each filtration step. -/
theorem termFinite_of_hcurve
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A)
      [GradedRing grading] [SupercommutativeAlgebra A grading] [GradedAlgebra 𝒜]
      (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      ∀ (Y : SmoothProjectiveComplexVariety)
        (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E)
        (L : ℕ)
        (φ : Module.Basis (Fin (L + 1)) ℚ
          (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
        (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
        (hunit : φ 0 = DirectSum.of _ 0
          (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
        (Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* A)
        (u : Fin (L + 1) → A)
        (_hcurve : ∀ c, Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∈
          grading (novikov_ring.actualNovikovGrading Y.over
            (TopologicalSpace.dim Y.over.left) c, 0))
        (_hcfin : ∀ m, {c | Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c) ∉ F m}.Finite)
        (i j k : Fin (L + 1)) (m : ℕ),
      ({p : effectiveNumericalCurveClasses Y.over.hom ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k p.1 p.2 ≠ 0 ∧
          Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit p.1) *
            (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
              (· ≤ ·)).map (fun l => u l.1 ^ p.2 l)).prod ∉ F m}.Finite) := by
  letI := laur.commRing
  letI := laur.algebra
  intro e grading 𝒜 _ _ _ F hG Y E hE L φ deg hφ hunit Fc u hcurve hcfin i j k m
  exact termFinite_of_coeffFinite (𝒜 := 𝒜)
    (u := fun l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} => u l.1)
    (hG.supercommute) (fun c => Fc (actualZBulkCurveMonomial Y E hE L φ deg hφ hunit c))
    (fun c => IsActualConeBulkStructure.grading_le (data := data) (e := e)
      (grading := grading) (𝒜 := 𝒜) (F := F) hG _ 0 _ (hcurve c))
    (fun c P => reducedCorrelatorCoefficient Y φ deg hφ i j k c P)
    (fun c => reducedCorrelatorCoefficient_finite Y φ deg hφ hunit i j k c)
    (F m) (hcfin m)

end HodgeAtoms
