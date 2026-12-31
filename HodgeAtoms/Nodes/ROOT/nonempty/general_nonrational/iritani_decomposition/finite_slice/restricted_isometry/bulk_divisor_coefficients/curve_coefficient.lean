module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.laurent_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

public section

open scoped Classical TensorProduct
namespace HodgeAtoms
open BlowupCoefficientRings

/-- Signed coefficient extraction on a Laurent curve monomial in any bulk enumeration. -/
theorem productCoeffLinear_laurentCurve
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] @coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ degM wt db data)
    {J : Type} [LinearOrder J] (val : M → Λ) (hval : Function.Injective val)
    (enum : J ≃ {a : ℕ // 0 < a}) (q : M) (k : ℤ)
    (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) :
    let : CommRing laur.1 := laur.2.1
    let : Algebra ℂ laur.1 := laur.2.2.1
    productCoeffLinear laur data e val enum n l m
      (e.symm (degreewiseCompletionCanonicalMap data.quotData
        ((laur.presentation.polynomialMap (LaurentPolynomial.T k) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] 1))) =
      if n = 0 ∧ l = (val q, k) ∧ m = 0 then 1 else 0 := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  rw [productCoeffLinear_apply, productCoeffFun_eq]
  by_cases hl : l.1 ∈ Set.range val
  · have hc : Classical.choose hl = q ↔ l.1 = val q := by
      rw [← hval.eq_iff, Classical.choose_spec hl]
    simp only [dite_eq_left hl, e.apply_symm_apply, canonicalLaurentCurveCoefficient hdu laur data, hc]
    by_cases hm : m = 0
    · subst m
      have hs : bulkKoszulSign (fun b => (db b : ℤ))
          (enum ∘ ((0 : J →₀ ℕ).toMultiset.sort (· ≤ ·)).get) = 1 := by
        simp [bulkKoszulSign_pow_eq]
      have hemp : (∅ : Finset {a : ℕ // 0 < a}).subtype (fun b => Odd (db b)) = ∅ := by
        ext
        simp
      simp [hs, hemp, Prod.ext_iff, and_comm, and_assoc]
    · rw [ite_eq_right (show ¬ (n = 0 ∧ l = (val q,k) ∧ m = 0) from fun h => hm h.2.2)]
      split_ifs with hr hidx
      · rfl
      · have hle : ∀ j, Odd (db (enum j)) → m j ≤ 1 :=
          fun j hj => le_of_not_gt fun h => hr ⟨j,hj,h⟩
        have hrec := reconstruct_idx enum db m hle
        dsimp only at hrec
        rw [(Prod.mk.inj hidx.2.1).1, (Prod.mk.inj hidx.2.1).2] at hrec
        exact (hm (by simpa using hrec.symm)).elim
      · exact mul_zero _
  · have hn : l ≠ (val q, k) := by
      rintro rfl
      exact hl ⟨q, rfl⟩
    simp [hl, hn]

end HodgeAtoms
