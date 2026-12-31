module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_term_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.monomial_facts

public section
namespace HodgeAtoms
open BlowupCoefficientRings
open scoped TensorProduct Classical
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- The specified curve and Laurent exponent determine both the bidegree and
a lower bound for the filtration of a transported canonical tensor. -/
theorem fourierCurveTensor_bounds {du : ℤ} (L : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {Q : AddSubmonoid M}
    {degM : Q →+ ℤ} {wt : Q →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ} :
    letI : CommRing L.carrier := L.commRing
    letI : Algebra ℂ L.carrier := L.algebra
    ∀ (data : ConeBulkCompletionData ℂ L.carrier L.grading Q degM wt db)
      {A : Type} [Ring A] [Algebra ℂ A]
      (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A)
      (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading parity F →
      ∀ (q : Q) (n : ℤ) (x : A),
        x = e.symm (degreewiseCompletionCanonicalMap data.quotData
          ((L.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ,db]))) →
        x ∈ grading (n * du + degM q, 0) ∧
          ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ wt q → x ∈ F m := by
  classical
  letI := L.commRing
  letI := L.algebra
  intro data A _ _ e grading parity F hG q n x hx
  rw [hx]
  exact ⟨canonicalMonomial_mem_grading data e grading parity F hG
      (L.presentation.polynomialMap (LaurentPolynomial.T n)) (n * du)
      (laurentT_mem_grading L n) q,
    fun m hm => canonicalMonomial_mem_filtration data e grading parity F hG
      (L.presentation.polynomialMap (LaurentPolynomial.T n)) (n * du)
      (laurentT_mem_grading L n) q m hm⟩

end HodgeAtoms
