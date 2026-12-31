module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.laurent_coefficient

public section

open scoped TensorProduct Classical
namespace HodgeAtoms
open BlowupCoefficientRings

/-- In two degree lists, matching zero-bulk coefficients identify the curve and exponent
of canonical Laurent terms. A substitution fixing the scalars and curves relates the terms. -/
theorem finiteSlice_curve_transport
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M]
    {f g : M →+ ℤ} {w v : M →+ ℝ} {d t : {a : ℕ // 0 < a} → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ g v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E),
    (∀ x, σ (laurentConeBulkScalar du laur M f w d D x) =
      laurentConeBulkScalar du laur M g v t E x) →
    (∀ k, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
      (laurentConeBulkGenerators du laur M g v t E).2.2.1 k) →
    ∀ (x : coneBulkCompletedAlgebra D) (y : coneBulkCompletedAlgebra E),
      (∃ (a : M) (n : ℤ), x = degreewiseCompletionCanonicalMap D.quotData
        ((laur.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single a (1 : ℂ)) ⊗ₜ[ℂ] 1)) →
      (∃ (a : M) (n : ℤ), y = degreewiseCompletionCanonicalMap E.quotData
        ((laur.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single a (1 : ℂ)) ⊗ₜ[ℂ] 1)) →
      (∀ q k, laur.presentation.coefficient 0 k (coneBulkCoefficient D q (0, ∅) x) =
        laur.presentation.coefficient 0 k (coneBulkCoefficient E q (0, ∅) y)) →
      σ x = y := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro σ hs hq x y hx hy h
  obtain ⟨a, n, rfl⟩ := hx
  obtain ⟨b, m, rfl⟩ := hy
  specialize h a n
  rw [canonicalLaurentCurveCoefficient hdu laur D, canonicalLaurentCurveCoefficient hdu laur E,
    if_pos ⟨rfl, rfl, rfl, rfl⟩] at h
  split at h
  · rename_i he
    obtain ⟨rfl, _, _, rfl⟩ := he
    exact sigma_laurent_curve_term laur D E σ hs hq _ _
  · exact (one_ne_zero h).elim

end HodgeAtoms
