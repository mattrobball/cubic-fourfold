module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_product
public section
open scoped Classical
namespace HodgeAtoms
open BlowupCoefficientRings
/-- Signed product coefficients at the identity after a coefficient-preserving change. -/
theorem finiteSlice_signed_identity_product
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : {a : ℕ // 0 < a} ≃ J)
    (hv : Function.Injective val) (θ : J → ℤ) (hθ : ∀ j, θ j = 2 - (db (enum.symm j) : ℤ))
    (β : M) (ν : ({a // Even (db a)} →₀ ℕ) × Finset {a // Odd (db a)})
    (n : ℕ) (k : ℤ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let R := coneBulkCompletedAlgebra data
    ∀ (x : R) (a : laur.1), coneBulkCoefficient data β ν x = a →
    let m : J →₀ ℕ := ν.1.sum (fun i r => Finsupp.single (enum i.val) r) +
      ∑ i ∈ ν.2, Finsupp.single (enum i.val) 1
    productCoeffLinear laur data (@AlgEquiv.refl ℂ ↥R _ _ _) val enum.symm n (val β, k) m x =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun i => enum i.val)).get •
        laur.presentation.coefficient n k a := by
  intro R x a ha m
  subst a
  have hs := finiteSlice_signed_product_coefficient laur data (@AlgEquiv.refl ℂ ↥R _ _ _)
    val enum.symm hv θ hθ β ν n k x
  simp only [Equiv.symm_symm] at hs
  exact hs

end HodgeAtoms
