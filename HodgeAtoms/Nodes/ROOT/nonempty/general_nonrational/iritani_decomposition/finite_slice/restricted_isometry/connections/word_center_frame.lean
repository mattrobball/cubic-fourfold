module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.product_frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent

public section
open scoped Classical TensorProduct
namespace HodgeAtoms
open BlowupCoefficientRings

/-- Transfer an enumerated reading to the tensor of coefficients with cochain basis vectors. -/
theorem finiteSlice_center_frame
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
    {S : Type} [AddCommGroup S] [Module ℂ S] (c : S →ₗ[ℂ] H) (b : I → S)
    (x : I → A)
    (y : I → @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 M inferInstance degM wt db data)
    (hxy : ∀ i, e (x i) = y i)
    (v : Λ × ℤ → (J →₀ ℕ) → Polynomial H)
    (hsupp : ∀ l m, l.1 ∉ Set.range val ∨ (∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let exp (ν : ({a // Even (db a)} →₀ ℕ) × Finset {a // Odd (db a)}) : J →₀ ℕ :=
      ν.1.sum (fun i r => Finsupp.single (enum.symm i.val) r) +
        ∑ i ∈ ν.2, Finsupp.single (enum.symm i.val) 1
    (∀ β ν n k, (v (val β, k) (exp ν)).coeff n =
      bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun i => enum.symm i.val)).get •
        ∑ i, laur.presentation.coefficient n k (coneBulkCoefficient data β ν (y i)) • c (b i)) →
    ∀ l m n, (v l m).coeff n = tensorCoefficient c
      (productCoeffLinear laur data e val enum n l m)
      ((TensorProduct.comm ℂ S A).symm (∑ i, x i ⊗ₜ[ℂ] b i)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro exp hread l m n
  have hf := finiteSlice_product_frame_reading laur data e val enum hv θ hθ
    (fun i => c (b i)) x v hsupp (by
      intro β ν n k
      rw [hread β ν n k]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hxy i]) l m n
  rw [hf, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.comm_symm_tmul, tensorCoefficient_tmul, tensorCoefficient_tmul, LinearMap.id_apply]

end HodgeAtoms
