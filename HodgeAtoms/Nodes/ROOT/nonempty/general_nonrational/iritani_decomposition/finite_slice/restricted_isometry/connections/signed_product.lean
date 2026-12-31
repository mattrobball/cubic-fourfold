module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.bounded_prodlist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent

public section
open scoped Classical
namespace HodgeAtoms
open BlowupCoefficientRings

/-- Convert the signed product coefficient in the connection formulas to
the signed coefficient used by the integral comparison graph. -/
theorem finiteSlice_signed_product_coefficient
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
    (β : M) (ν : ({a // Even (db a)} →₀ ℕ) × Finset {a // Odd (db a)})
    (n : ℕ) (k : ℤ) (x : A) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let m : J →₀ ℕ := ν.1.sum (fun i r => Finsupp.single (enum.symm i.val) r) +
      ∑ i ∈ ν.2, Finsupp.single (enum.symm i.val) 1
    productCoeffLinear laur data e val enum n (val β, k) m x =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun i => enum.symm i.val)).get •
        laur.presentation.coefficient n k (coneBulkCoefficient data β ν (e x)) := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro m
  have hm (i : {a // Odd (db a)}) : m (enum.symm i.val) = if i ∈ ν.2 then 1 else 0 :=
    enumerationExponent_apply_odd db enum.symm ν i
  have hrep : ¬ ∃ j, Odd (db (enum j)) ∧ 1 < m j := by
    rintro ⟨j, hj, hlt⟩
    have h := hm ⟨enum j, hj⟩
    rw [Equiv.symm_apply_apply] at h
    split at h <;> omega
  have hd (i) : Finsupp.domCongr enum m i = m (enum.symm i) := by
    rw [Finsupp.domCongr_apply]
    exact Finsupp.equivMapDomain_apply enum m i
  have he : (Finsupp.domCongr enum m).subtypeDomain (fun i => Even (db i)) = ν.1 := by
    ext i
    rw [Finsupp.subtypeDomain_apply, hd]
    exact enumerationExponent_apply_even db enum.symm ν i
  have ho : (Finsupp.domCongr enum m).support.subtype (fun i => Odd (db i)) = ν.2 := by
    ext i
    rw [Finset.mem_subtype, Finsupp.mem_support_iff, hd, hm i]
    split <;> simp [*]
  have hl : val β ∈ Set.range val := ⟨β, rfl⟩
  have hvβ : Classical.choose hl = β := hv (Classical.choose_spec hl)
  have hs := bulkKoszulSign_enum_eq db enum θ hθ ν
  rw [productCoeffLinear_apply, productCoeffFun_eq]
  dsimp only
  rw [dite_eq_left hl, ite_eq_right hrep, hvβ, he, ho, hs, zsmul_eq_mul]

end HodgeAtoms
