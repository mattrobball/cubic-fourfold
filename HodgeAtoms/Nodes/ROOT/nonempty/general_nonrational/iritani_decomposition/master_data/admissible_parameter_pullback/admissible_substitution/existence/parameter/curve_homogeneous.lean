module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.monomial_facts

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false
set_option cleanup.letToHave false

section

variable (Y : SmoothProjectiveComplexVariety)
  (E : InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E)
  (L : ℕ)
  (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
  (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
  (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint Y.over))))
  (degA : ℤ)
  (laur : LaurentGradedCompletionData ℂ 2 degA)
  (M : Type) [AddCommMonoid M]
  (degM : M →+ ℤ) (wt : M →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ)
  (A : Type) [CommRing A] [Algebra ℂ A]

/-- For a blowup target completion with an actual cone-bulk structure, an image of the curve
monomial of every effective numerical curve class `c` is homogeneous of the degree
`actualNovikovGrading c`, provided its value is the canonical monomial at the image class with
its Laurent exponent and the degree identity holds. -/
@[blueprint "HodgeAtoms.curveHomogeneous_ofX"]
theorem curveHomogeneous_ofX :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (tgt : ConeBulkCompletionData ℂ laur.1 laur.2.2.2.1 M degM wt d)
      (eTgt : A ≃ₐ[ℂ] coneBulkCompletedAlgebra tgt)
      (grading : ℤ × ZMod 2 → Submodule ℂ A)
      (𝒜 : ZMod 2 → Submodule ℂ A)
      (F : ℕ → Ideal A)
      (hG : IsActualConeBulkStructure tgt eTgt grading 𝒜 F)
      (Fc : actualZBulkSeriesRing Y E hE L φ e hφ hunit →+* A)
      (κ : effectiveNumericalCurveClasses Y.over.hom → M)
      (ν : effectiveNumericalCurveClasses Y.over.hom → ℤ)
      (hFc : ∀ c, Fc (actualZBulkCurveMonomial Y E hE L φ e hφ hunit c) =
        eTgt.symm (degreewiseCompletionCanonicalMap tgt.quotData
          ((laur.presentation.polynomialMap (LaurentPolynomial.T (ν c)) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (κ c) (1 : ℂ)) ⊗ₜ[ℂ] 1)))
      (hdeg : ∀ c, degM (κ c) + ν c * degA =
        novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) c),
    ∀ c : effectiveNumericalCurveClasses Y.over.hom,
      Fc (actualZBulkCurveMonomial Y E hE L φ e hφ hunit c) ∈
        grading (novikov_ring.actualNovikovGrading Y.over
          (TopologicalSpace.dim Y.over.left) c, 0) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro tgt eTgt grading 𝒜 F hG Fc κ ν hFc hdeg c
  have hscalar : ∀ k : ℤ, laur.presentation.polynomialMap (LaurentPolynomial.T k) ∈
      laur.2.2.2.1 (k * degA) := by
    intro k
    have hT : ∀ (k' : ℤ) (jj : ℕ),
        ((LaurentPolynomial.T k : LaurentPolynomial (Polynomial ℂ)).coeff k').coeff jj ≠ 0 →
          (jj : ℤ) * 2 + k' * degA = k * degA := by
      intro k' jj h
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply] at h
      split_ifs at h with hk
      · rw [Polynomial.coeff_one] at h
        split_ifs at h with hjj
        · subst hjj; subst hk; simp
        · exact absurd rfl h
      · exact absurd (Polynomial.coeff_zero jj) h
    have h := laur.presentation.polynomialMap_eq (k * degA)
      ⟨LaurentPolynomial.T k, hT⟩
    change laur.presentation.polynomialMap (LaurentPolynomial.T k) ∈
      laur.2.2.2.1 (k * degA)
    rw [h]
    exact SetLike.coe_mem _
  have hmem := canonicalMonomial_mem_grading tgt eTgt grading 𝒜 F hG
    (laur.presentation.polynomialMap (LaurentPolynomial.T (ν c))) (ν c * degA)
    (hscalar (ν c)) (κ c)
  rw [hFc c, ← hdeg c, add_comm]
  exact hmem

end

end HodgeAtoms
