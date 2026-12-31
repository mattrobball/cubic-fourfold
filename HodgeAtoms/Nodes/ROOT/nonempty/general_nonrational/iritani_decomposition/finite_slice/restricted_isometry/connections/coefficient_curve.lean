module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.curve_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.canonical_of_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext

public section
open scoped TensorProduct Classical
namespace HodgeAtoms
open BlowupCoefficientRings

/-- The two readings of a Novikov single in the descended coefficient formulas are
compatible with substitution, even without a separate proof of membership in the cone. -/
theorem finiteSlice_coefficient_curve
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {Λ : Type} [AddCommMonoid Λ] {M : AddSubmonoid Λ}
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
    ∀ (a : Λ) (n : ℤ) (x : coneBulkCompletedAlgebra D) (y : coneBulkCompletedAlgebra E),
      (∀ q mb j k, laur.presentation.coefficient j k (coneBulkCoefficient D q mb x) =
        if q.val = a ∧ mb = (0, ∅) ∧ j = 0 ∧ k = n then 1 else 0) →
      (∀ q mb j k, laur.presentation.coefficient j k (coneBulkCoefficient E q mb y) =
        if q.val = a ∧ mb = (0, ∅) ∧ j = 0 ∧ k = n then 1 else 0) →
      σ x = y := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro σ hs hq a n x y hx hy
  by_cases ha : a ∈ M
  · let b : M := ⟨a, ha⟩
    refine finiteSlice_curve_transport hdu laur D E σ hs hq x y ⟨b, n, ?_⟩ ⟨b, n, ?_⟩ ?_
    · apply eq_canonicalLaurentCurve_of_coefficients hdu laur D x b n
      intro q mb j k
      dsimp only
      rw [hx]
      exact ⟨fun hp => ite_eq_left hp, fun hp => ite_eq_right hp⟩
    · apply eq_canonicalLaurentCurve_of_coefficients hdu laur E y b n
      intro q mb j k
      dsimp only
      rw [hy]
      exact ⟨fun hp => ite_eq_left hp, fun hp => ite_eq_right hp⟩
    · intro q k
      simp [hx, hy]
  · have ne : ∀ q : M, q.val ≠ a := fun q h => ha (h ▸ q.property)
    have h0 : x = 0 := by
      apply coneBulk_eq_of_laurentCoefficient laur D
      intro q mb j k
      rw [hx, ite_eq_right (fun h => ne q h.1), map_zero, map_zero]
    rw [h0, map_zero]
    apply coneBulk_eq_of_laurentCoefficient laur E
    intro q mb j k
    rw [hy, ite_eq_right (fun h => ne q h.1), map_zero, map_zero]

end HodgeAtoms
