module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.connection_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.block_intertwining_abstract

public section
open CategoryTheory
open scoped TensorProduct Classical
namespace HodgeAtoms

/-- Transfer of a block from regular columns when the products are specified
directly. No injection of the center basis into the master coordinates is needed. -/
theorem finiteSlice_horizontal_of_products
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
    (hm₁ : ∀ x y, ρ.toLinearMap.rTensor H₁ (m₁ x y) =
      n₁ (ρ.toLinearMap.rTensor H₁ x) (ρ.toLinearMap.rTensor H₁ y))
    (hn₁ : ∀ (r : B) x y, n₁ (r • x) y = r • n₁ x y)
    {H₂ I₂ : Type} [AddCommGroup H₂] [Module ℂ H₂] [Fintype I₂]
    (b₂ : I₂ → H₂) (u₂ : I₂ → A) (κ₂ : Ξ → H₂)
    (m₂ : (A ⊗[ℂ] H₂) →+ (A ⊗[ℂ] H₂) →+ (A ⊗[ℂ] H₂))
    (n₂ : (B ⊗[ℂ] H₂) →+ (B ⊗[ℂ] H₂) →+ (B ⊗[ℂ] H₂))
    (hm₂ : ∀ x y, ρ.toLinearMap.rTensor H₂ (m₂ x y) =
      n₂ (ρ.toLinearMap.rTensor H₂ x) (ρ.toLinearMap.rTensor H₂ y))
    (hn₂ : ∀ (r : B) x y, n₂ (r • x) y = r • n₂ x y)
    (bT : Module.Basis K ℂ H₁) (v : M → H₂) (ψ : M → K → A) :
    let e₁ := TensorProduct.comm ℂ H₁ B
    let pull₁ := parameterPullbackOperators B d ops b₁ (ρ ∘ u₁) n₁ κ₁ χ weight
    let up₁ (s : A ⊗[ℂ] H₁) (δ : A →ₗ[ℂ] A) (c : H₁) :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor H₁ s +
        m₁ ((1 : A) ⊗ₜ[ℂ] c + δ.rTensor H₁ (∑ i, u₁ i ⊗ₜ[ℂ] b₁ i)) s
    let e₂ := TensorProduct.comm ℂ H₂ B
    let pull₂ := parameterPullbackOperators B d ops b₂ (ρ ∘ u₂) n₂ κ₂ χ weight
    let up₂ (s : A ⊗[ℂ] H₂) (δ : A →ₗ[ℂ] A) (c : H₂) :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor H₂ s +
        m₂ ((1 : A) ⊗ₜ[ℂ] c + δ.rTensor H₂ (∑ i, u₂ i ⊗ₜ[ℂ] b₂ i)) s
    ((∀ k, ∃ T : (H₁ ⊗[ℂ] B) →+ (H₁ ⊗[ℂ] B), (∀ x, T x = pull₁.1 k x) ∧
      ∀ c x, e₁ (T (e₁.symm (c • e₁ x))) = (zB * ops.bulkDerivative k c) • e₁ x +
        (if Odd (d k) then ops.parity c else c) • e₁ (T x)) ∧
    (∀ ξ, ∃ T : (H₁ ⊗[ℂ] B) →+ (H₁ ⊗[ℂ] B), (∀ x, T x = pull₁.2 ξ x) ∧
      ∀ c x, e₁ (T (e₁.symm (c • e₁ x))) =
        (zB * ops.curveDerivation (χ ξ) (weight ξ) c) • e₁ x + c • e₁ (T x))) →
    ((∀ k, ∃ T : (H₂ ⊗[ℂ] B) →+ (H₂ ⊗[ℂ] B), (∀ x, T x = pull₂.1 k x) ∧
      ∀ c x, e₂ (T (e₂.symm (c • e₂ x))) = (zB * ops.bulkDerivative k c) • e₂ x +
        (if Odd (d k) then ops.parity c else c) • e₂ (T x)) ∧
    (∀ ξ, ∃ T : (H₂ ⊗[ℂ] B) →+ (H₂ ⊗[ℂ] B), (∀ x, T x = pull₂.2 ξ x) ∧
      ∀ c x, e₂ (T (e₂.symm (c • e₂ x))) =
        (zB * ops.curveDerivation (χ ξ) (weight ξ) c) • e₂ x + c • e₂ (T x))) →
    (∀ ξ k, ∃ s : K → A,
      up₁ (1 ⊗ₜ[ℂ] bT k) (D ξ) (κ₁ ξ) = ∑ k', s k' ⊗ₜ[ℂ] bT k' ∧
      up₂ (∑ i, ψ i k ⊗ₜ[ℂ] v i) (D ξ) (κ₂ ξ) = ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i) →
    (∀ k j, ∃ s : K → A,
      up₁ (1 ⊗ₜ[ℂ] bT k) (E j) 0 = ∑ k', s k' ⊗ₜ[ℂ] bT k' ∧
      up₂ (∑ i, ψ i k ⊗ₜ[ℂ] v i) (E j) 0 = ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i) →
    finiteSliceHorizontal bT v (fun i k => ρ (ψ i k))
      (fun α => pull₁.1 (τ α)) (fun α => pull₂.1 (τ α)) pull₁.2 pull₂.2 := by
  intro e₁ pull₁ up₁ e₂ pull₂ up₂ h₁ h₂ hdiv hbulk
  apply (finiteSliceHorizontal_iff ..).2
  constructor
  · intro α
    obtain ⟨w, hw, h⟩ := hB α
    have h0 : ∀ x, ops.bulkDerivative (τ α) (ρ x) =
        ρ ((0 : A →ₗ[ℂ] A) x) + ∑ j ∈ S, w j * ρ (E j x) :=
      fun x => by rw [h, LinearMap.zero_apply, map_zero, zero_add]
    refine finiteSlice_intertwining_of_descends ρ S w bT v ψ (pull₁.1 (τ α)) (pull₂.1 (τ α))
      (fun c => zB * ops.bulkDerivative (τ α) c) (fun c => if Odd (d (τ α)) then ops.parity c else c)
      (fun s => up₁ s 0 0) (fun j s => up₁ s (E j) 0)
      (fun s => up₂ s 0 0) (fun j s => up₂ s (E j) 0)
      ?_ ?_ ?_ hbulk
    · obtain ⟨T, ht, hl⟩ := h₁.1 (τ α)
      refine ⟨T, ht, hl, fun s => ?_⟩
      rw [ht]
      exact (parameterPullbackOperators_finite_chain A B ρ d z hz ops b₁ u₁ m₁ n₁
        hm₁ hn₁ κ₁ χ weight S w hw 0 E s).1 (τ α) h0
    · obtain ⟨T, ht, hl⟩ := h₂.1 (τ α)
      refine ⟨T, ht, hl, fun s => ?_⟩
      rw [ht]
      exact (parameterPullbackOperators_finite_chain A B ρ d z hz ops b₂ u₂ m₂ n₂
        hm₂ hn₂ κ₂ χ weight S w hw 0 E s).1 (τ α) h0
    · intro k
      refine ⟨fun _ => 0, ?_, ?_⟩ <;>
        simp only [up₁, up₂, TensorProduct.tmul_zero, TensorProduct.zero_tmul, zero_mul,
          Finset.sum_const_zero, LinearMap.comp_zero, LinearMap.rTensor_zero,
          LinearMap.zero_apply, zero_add, map_zero, AddMonoidHom.zero_apply]
  · intro ξ
    obtain ⟨w, hw, h⟩ := hD ξ
    refine finiteSlice_intertwining_of_descends ρ S w bT v ψ (pull₁.2 ξ) (pull₂.2 ξ)
      (fun c => zB * ops.curveDerivation (χ ξ) (weight ξ) c) id
      (fun s => up₁ s (D ξ) (κ₁ ξ)) (fun j s => up₁ s (E j) 0)
      (fun s => up₂ s (D ξ) (κ₂ ξ)) (fun j s => up₂ s (E j) 0)
      ?_ ?_ (hdiv ξ) hbulk
    · obtain ⟨T, ht, hl⟩ := h₁.2 ξ
      refine ⟨T, ht, hl, fun s => ?_⟩
      rw [ht]
      exact (parameterPullbackOperators_finite_chain A B ρ d z hz ops b₁ u₁ m₁ n₁
        hm₁ hn₁ κ₁ χ weight S w hw (D ξ) E s).2 ξ h
    · obtain ⟨T, ht, hl⟩ := h₂.2 ξ
      refine ⟨T, ht, hl, fun s => ?_⟩
      rw [ht]
      exact (parameterPullbackOperators_finite_chain A B ρ d z hz ops b₂ u₂ m₂ n₂
        hm₂ hn₂ κ₂ χ weight S w hw (D ξ) E s).2 ξ h

end HodgeAtoms
