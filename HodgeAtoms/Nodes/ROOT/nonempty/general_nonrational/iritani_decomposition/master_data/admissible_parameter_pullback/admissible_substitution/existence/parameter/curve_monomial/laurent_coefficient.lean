module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff

public section
namespace HodgeAtoms
open BlowupCoefficientRings
open scoped TensorProduct Classical
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- A Laurent curve monomial contributes only at its own curve and Laurent exponent,
at zero bulk and zero descendant degree. -/
theorem canonicalLaurentCurveCoefficient {degA : ℤ} (hneg : degA < 0)
    (L : LaurentGradedCompletionData ℂ 2 degA)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {db : {a : ℕ // 0 < a} → ℕ} :
    letI : CommRing L.carrier := L.commRing
    letI : Algebra ℂ L.carrier := L.algebra
    ∀ (data : ConeBulkCompletionData ℂ L.carrier L.grading M degM wt db)
      (a : M) (n : ℤ) (q : M) (mb : BulkIndex[db]) (j : ℕ) (k : ℤ),
      L.presentation.coefficient j k (coneBulkCoefficient data q mb
        (degreewiseCompletionCanonicalMap data.quotData
          ((L.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single a (1 : ℂ)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ,db])))) =
        if q = a ∧ mb = (0, ∅) ∧ j = 0 ∧ k = n then 1 else 0 := by
  let : CommRing L.carrier := L.commRing
  let : Algebra ℂ L.carrier := L.algebra
  intro data a n q mb j k
  let bext : Module.Basis (OddIdx[db]) ℂ (OddIdx[db] →₀ ℂ) :=
    Finsupp.basisSingleOne (R := ℂ)
  let B : Module.Basis (BulkIndex[db]) ℂ (BulkPoly[ℂ, db]) :=
    (MvPolynomial.basisMonomials EvenIdx[db] ℂ).tensorProduct bext.ExteriorAlgebra
  let zmb : BulkIndex[db] := ((0 : EvenIdx[db] →₀ ℕ), (∅ : Finset OddIdx[db]))
  have hB0 : B zmb = 1 := by
    change ((MvPolynomial.basisMonomials EvenIdx[db] ℂ).tensorProduct
      bext.ExteriorAlgebra) ((0, ∅) : BulkIndex[db]) = 1
    rw [Module.Basis.tensorProduct_apply]
    have h1 : (MvPolynomial.basisMonomials EvenIdx[db] ℂ) (0 : EvenIdx[db] →₀ ℕ) = 1 := by
      change MvPolynomial.monomial (0 : EvenIdx[db] →₀ ℕ) (1 : ℂ) = 1
      simp
    have h2 : bext.ExteriorAlgebra (∅ : Finset OddIdx[db]) = 1 := by
      simp [ExteriorAlgebra.basis_apply]
    rw [h1, h2]
    exact (Algebra.TensorProduct.one_def).symm
  rw [finiteConeBulkCoefficientCanonical, ← hB0, coneTensorCoefficient_basis]
  by_cases h : zmb = mb ∧ a = q
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl,rfl⟩, coefficient_polynomialMap hneg, LaurentPolynomial.T_apply]
    by_cases hk : n = k
    · subst k
      simp [zmb, Polynomial.coeff_one]
    · simp [hk, Ne.symm hk]
  · rw [ite_eq_right h, map_zero, ite_eq_right]
    exact fun e => h ⟨e.2.1.symm, e.1.symm⟩

end HodgeAtoms
