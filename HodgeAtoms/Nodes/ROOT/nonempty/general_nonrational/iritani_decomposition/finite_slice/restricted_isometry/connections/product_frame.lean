module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent

public section
open scoped Classical TensorProduct
namespace HodgeAtoms
open BlowupCoefficientRings

/-- A reading on enumerated monomials suffices for the connection formulas,
which ask for the coefficients at all exponents. -/
theorem finiteSlice_product_frame_reading
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt db data)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (hv : Function.Injective val) (θ : J → ℤ) (hθ : ∀ j, θ j = 2 - (db (enum j) : ℤ))
    {I H : Type} [Fintype I] [Ring H] [Algebra ℂ H]
    (b : I → H) (x : I → A) (v : Λ × ℤ → (J →₀ ℕ) → Polynomial H)
    (hsupp : ∀ l m, l.1 ∉ Set.range val ∨ (∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let exp (ν : ({a // Even (db a)} →₀ ℕ) × Finset {a // Odd (db a)}) : J →₀ ℕ :=
      ν.1.sum (fun i r => Finsupp.single (enum.symm i.val) r) +
        ∑ i ∈ ν.2, Finsupp.single (enum.symm i.val) 1
    (∀ β ν n k, (v (val β, k) (exp ν)).coeff n =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun i => enum.symm i.val)).get •
        ∑ i, laur.presentation.coefficient n k (coneBulkCoefficient data β ν (e (x i))) • b i) →
    ∀ l m n, (v l m).coeff n = tensorCoefficient LinearMap.id
      (productCoeffLinear laur data e val enum n l m) (∑ i, b i ⊗ₜ[ℂ] x i) := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro exp hread l m n
  rw [map_sum]
  simp only [tensorCoefficient_tmul, LinearMap.id_apply]
  by_cases hout : l.1 ∈ Set.range val
  · by_cases hr : ∃ j, Odd (θ j) ∧ 1 < m j
    · rw [hsupp l m (.inr hr), Polynomial.coeff_zero]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [productCoeffLinear_apply, productCoeffFun_repeated, zero_smul]
      simpa only [hθ] using hr
    obtain ⟨ν, hν⟩ := (mem_range_enumerationExponent_iff db enum.symm m).mpr (by
      intro i hi
      apply le_of_not_gt
      intro hgt
      apply hr
      refine ⟨enum.symm i, ?_, hgt⟩
      rw [hθ, Equiv.apply_symm_apply]
      obtain ⟨q, hq⟩ := hi
      exact ⟨-(q : ℤ), by omega⟩)
    rcases l with ⟨q, k⟩
    obtain ⟨β, rfl⟩ := (show q ∈ Set.range val from hout)
    change exp ν = m at hν
    subst m
    rw [hread, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_assoc]
    exact congrArg (fun z : ℂ => z • b i)
      (finiteSlice_signed_product_coefficient laur data e val enum hv θ hθ β ν n k (x i)).symm
  · rw [hsupp l m (.inl hout), Polynomial.coeff_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [productCoeffLinear_apply, productCoeffFun_eq]
    simp only [dite_eq_right hout, zero_smul]

end HodgeAtoms
