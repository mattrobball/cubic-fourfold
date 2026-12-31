module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.connection_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.block_intertwining_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.products

public section
open CategoryTheory
open scoped TensorProduct Classical
namespace HodgeAtoms

/-- Two regular quantum products carried by a substitution, with their connection operators and
twisted Leibniz rules, and a comparison matrix whose columns satisfy the connection equations before
the substitution: the matrix is horizontal after the substitution. -/
theorem finiteSlice_horizontal_of_blocks
    (A B : AlgCat.{0} ℂ) (ρ : A →ₐ[ℂ] B) [TopologicalSpace B]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (z : A) {zB a : B} (hz : ρ z = zB) {Q : C → B} {b : {k : ℕ // 0 < k} → B}
    (ops : LaurentConeBulkOperators B C d zB a Q b)
    {Ξ : Type} (χ : Ξ → C →+ ℂ) (weight : Ξ → ℂ)
    {J : Type} (S : Finset J) (E : J → A →ₗ[ℂ] A) (D : Ξ → A →ₗ[ℂ] A)
    {K M : Type} [Fintype K] [Fintype M] (τ : K → {n : ℕ // 0 < n})
    (hB : ∀ k, ∃ w : J → B, (∀ i ∈ S, zB * w i = w i * zB) ∧
      ∀ x, ops.bulkDerivative (τ k) (ρ x) = ∑ j ∈ S, w j * ρ (E j x))
    (hD : ∀ ξ, ∃ w : J → B, (∀ i ∈ S, zB * w i = w i * zB) ∧
      ∀ x, ops.curveDerivation (χ ξ) (weight ξ) (ρ x) =
        ρ (D ξ x) + ∑ j ∈ S, w j * ρ (E j x))
    {H₁ I₁ : Type} [AddCommGroup H₁] [Module ℂ H₁] [Fintype I₁]
    (b₁ : I₁ → H₁) (u₁ : I₁ → A) (κ₁ : Ξ → H₁)
    (m₁ : (A ⊗[ℂ] H₁) →+ (A ⊗[ℂ] H₁) →+ (A ⊗[ℂ] H₁))
    (n₁ : (B ⊗[ℂ] H₁) →+ (B ⊗[ℂ] H₁) →+ (B ⊗[ℂ] H₁))
    {H₂ I₂ : Type} [AddCommGroup H₂] [Module ℂ H₂] [Fintype I₂]
    (b₂ : I₂ → H₂) (u₂ : I₂ → A) (κ₂ : Ξ → H₂)
    (m₂ : (A ⊗[ℂ] H₂) →+ (A ⊗[ℂ] H₂) →+ (A ⊗[ℂ] H₂))
    (n₂ : (B ⊗[ℂ] H₂) →+ (B ⊗[ℂ] H₂) →+ (B ⊗[ℂ] H₂))
    (p₁ : ({k : ℕ // 0 < k} → H₁ ⊗[ℂ] B → H₁ ⊗[ℂ] B) × (Ξ → H₁ ⊗[ℂ] B → H₁ ⊗[ℂ] B))
    (h₁ : (∀ x y, ρ.toLinearMap.rTensor H₁ (m₁ x y) =
        n₁ (ρ.toLinearMap.rTensor H₁ x) (ρ.toLinearMap.rTensor H₁ y)) ∧
      (∀ (r : B) x y, n₁ (r • x) y = r • n₁ x y) ∧
      parameterPullbackOperators B d ops b₁ (ρ ∘ u₁) n₁ κ₁ χ weight = p₁ ∧
      (∀ k, ∃ T : (H₁ ⊗[ℂ] B) →+ (H₁ ⊗[ℂ] B),
        (∀ x, T x = (parameterPullbackOperators B d ops b₁ (ρ ∘ u₁) n₁ κ₁ χ weight).1 k x) ∧
        ∀ c x, TensorProduct.comm ℂ H₁ B (T ((TensorProduct.comm ℂ H₁ B).symm
            (c • TensorProduct.comm ℂ H₁ B x))) =
          (zB * ops.bulkDerivative k c) • TensorProduct.comm ℂ H₁ B x +
            (if Odd (d k) then ops.parity c else c) • TensorProduct.comm ℂ H₁ B (T x)) ∧
      ∀ ξ, ∃ T : (H₁ ⊗[ℂ] B) →+ (H₁ ⊗[ℂ] B),
        (∀ x, T x = (parameterPullbackOperators B d ops b₁ (ρ ∘ u₁) n₁ κ₁ χ weight).2 ξ x) ∧
        ∀ c x, TensorProduct.comm ℂ H₁ B (T ((TensorProduct.comm ℂ H₁ B).symm
            (c • TensorProduct.comm ℂ H₁ B x))) =
          (zB * ops.curveDerivation (χ ξ) (weight ξ) c) • TensorProduct.comm ℂ H₁ B x +
            c • TensorProduct.comm ℂ H₁ B (T x))
    (p₂ : ({k : ℕ // 0 < k} → H₂ ⊗[ℂ] B → H₂ ⊗[ℂ] B) × (Ξ → H₂ ⊗[ℂ] B → H₂ ⊗[ℂ] B))
    (h₂ : (∀ x y, ρ.toLinearMap.rTensor H₂ (m₂ x y) =
        n₂ (ρ.toLinearMap.rTensor H₂ x) (ρ.toLinearMap.rTensor H₂ y)) ∧
      (∀ (r : B) x y, n₂ (r • x) y = r • n₂ x y) ∧
      parameterPullbackOperators B d ops b₂ (ρ ∘ u₂) n₂ κ₂ χ weight = p₂ ∧
      (∀ k, ∃ T : (H₂ ⊗[ℂ] B) →+ (H₂ ⊗[ℂ] B),
        (∀ x, T x = (parameterPullbackOperators B d ops b₂ (ρ ∘ u₂) n₂ κ₂ χ weight).1 k x) ∧
        ∀ c x, TensorProduct.comm ℂ H₂ B (T ((TensorProduct.comm ℂ H₂ B).symm
            (c • TensorProduct.comm ℂ H₂ B x))) =
          (zB * ops.bulkDerivative k c) • TensorProduct.comm ℂ H₂ B x +
            (if Odd (d k) then ops.parity c else c) • TensorProduct.comm ℂ H₂ B (T x)) ∧
      ∀ ξ, ∃ T : (H₂ ⊗[ℂ] B) →+ (H₂ ⊗[ℂ] B),
        (∀ x, T x = (parameterPullbackOperators B d ops b₂ (ρ ∘ u₂) n₂ κ₂ χ weight).2 ξ x) ∧
        ∀ c x, TensorProduct.comm ℂ H₂ B (T ((TensorProduct.comm ℂ H₂ B).symm
            (c • TensorProduct.comm ℂ H₂ B x))) =
          (zB * ops.curveDerivation (χ ξ) (weight ξ) c) • TensorProduct.comm ℂ H₂ B x +
            c • TensorProduct.comm ℂ H₂ B (T x))
    (bT : Module.Basis K ℂ H₁) (basisT : K → H₁) (hbT : ∀ k, bT k = basisT k)
    (v : M → H₂) (ψ : M → K → A)
    (hcD : ∀ ξ k, ∃ s : K → A,
      ((LinearMap.mulLeft ℂ z) ∘ₗ D ξ).rTensor H₁ (1 ⊗ₜ[ℂ] basisT k) +
        m₁ ((1 : A) ⊗ₜ[ℂ] κ₁ ξ + (D ξ).rTensor H₁ (∑ i, u₁ i ⊗ₜ[ℂ] b₁ i)) (1 ⊗ₜ[ℂ] basisT k) =
          ∑ k', s k' ⊗ₜ[ℂ] basisT k' ∧
      ((LinearMap.mulLeft ℂ z) ∘ₗ D ξ).rTensor H₂ (∑ i, ψ i k ⊗ₜ[ℂ] v i) +
        m₂ ((1 : A) ⊗ₜ[ℂ] κ₂ ξ + (D ξ).rTensor H₂ (∑ i, u₂ i ⊗ₜ[ℂ] b₂ i)) (∑ i, ψ i k ⊗ₜ[ℂ] v i) =
          ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i)
    (hcB : ∀ j k, ∃ s : K → A,
      ((LinearMap.mulLeft ℂ z) ∘ₗ E j).rTensor H₁ (1 ⊗ₜ[ℂ] basisT k) +
        m₁ ((1 : A) ⊗ₜ[ℂ] 0 + (E j).rTensor H₁ (∑ i, u₁ i ⊗ₜ[ℂ] b₁ i)) (1 ⊗ₜ[ℂ] basisT k) =
          ∑ k', s k' ⊗ₜ[ℂ] basisT k' ∧
      ((LinearMap.mulLeft ℂ z) ∘ₗ E j).rTensor H₂ (∑ i, ψ i k ⊗ₜ[ℂ] v i) +
        m₂ ((1 : A) ⊗ₜ[ℂ] 0 + (E j).rTensor H₂ (∑ i, u₂ i ⊗ₜ[ℂ] b₂ i)) (∑ i, ψ i k ⊗ₜ[ℂ] v i) =
          ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i) :
    finiteSliceHorizontal basisT v (fun i k => ρ (ψ i k))
      (fun α => p₁.1 (τ α)) (fun α => p₂.1 (τ α)) p₁.2 p₂.2 := by
  obtain rfl : ⇑bT = basisT := funext hbT
  obtain ⟨hm₁, hn₁, rfl, hB₁, hD₁⟩ := h₁
  obtain ⟨hm₂, hn₂, rfl, hB₂, hD₂⟩ := h₂
  exact finiteSlice_horizontal_of_products A B ρ d z hz ops χ weight S E D τ hB hD
    b₁ u₁ κ₁ m₁ n₁ hm₁ hn₁ b₂ u₂ κ₂ m₂ n₂ hm₂ hn₂ bT v ψ ⟨hB₁, hD₁⟩ ⟨hB₂, hD₂⟩ hcD
    fun k j => hcB j k

end HodgeAtoms
