module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.laurent_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_term_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.monomial_facts

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped TensorProduct Classical

/-- A family of canonical Laurent monomials has the prescribed grading. On any part of
the family with finite fibers over the detected curve exponents, only finitely many
members survive each filtration cutoff. -/
theorem finite_curveImages_of_coefficient_fibers
    {du : ℤ} (hneg : du < 0) (L : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ L.carrier L.commRing L.algebra
      L.grading M _ degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A] {C : Type*} :
    letI := L.commRing
    letI := L.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ B : ℝ, {a | wt a < B}.Finite) →
      ∀ (Q : C → A) (deg : C → ℤ) (P : C → Prop),
      (∀ c, ∃ (k : M) (n : ℤ), Q c =
        e.symm (degreewiseCompletionCanonicalMap data.quotData
          ((L.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single k (1 : ℂ)) ⊗ₜ[ℂ] 1)) ∧ degM k + n * du = deg c) →
      (∀ (κ : C → M) (ν : C → ℤ),
        (∀ c, L.presentation.coefficient 0 (ν c)
          (coneBulkCoefficient data (κ c) (0, ∅) (e (Q c))) ≠ 0) →
        ∀ β, {c | κ c = β ∧ P c}.Finite) →
      (∀ c, Q c ∈ grading (deg c, 0)) ∧
      ∀ m : ℕ, {c | Q c ∉ F m ∧ P c}.Finite := by
  let := L.commRing
  let := L.algebra
  intro e grading 𝒜 F hG hwt Q deg P hval hfiber
  choose κ ν hv hd using hval
  constructor
  · intro c
    rw [hv c, ← hd c, add_comm]
    exact canonicalMonomial_mem_grading data e grading 𝒜 F hG
      (L.presentation.polynomialMap (LaurentPolynomial.T (ν c))) (ν c * du)
      (laurentT_mem_grading L (ν c)) (κ c)
  have hne : ∀ c, L.presentation.coefficient 0 (ν c)
      (coneBulkCoefficient data (κ c) (0, ∅) (e (Q c))) ≠ 0 := by
    intro c
    rw [hv c, AlgEquiv.apply_symm_apply, canonicalLaurentCurveCoefficient hneg L data,
      ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
    exact one_ne_zero
  intro m
  refine ((hwt ((m + 1 : ℕ) : ℝ)).biUnion (fun β _ => hfiber κ ν hne β)).subset ?_
  intro c hc
  have hlt : wt (κ c) < ((m + 1 : ℕ) : ℝ) := by
    by_contra h
    apply hc.1
    rw [hv c]
    exact canonicalMonomial_mem_filtration data e grading 𝒜 F hG
      (L.presentation.polynomialMap (LaurentPolynomial.T (ν c))) (ν c * du)
      (laurentT_mem_grading L (ν c)) (κ c) m (le_of_not_gt h)
  exact Set.mem_biUnion (x := κ c) hlt ⟨rfl, hc.2⟩

end HodgeAtoms
