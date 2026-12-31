module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.specialize_columns

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- `finiteSlice_intertwining_of_finite_chain` for two operators `P₁`, `P₂` that are given with
their lifts: on the image of `s` each is the image of a lift of `s`, plus finitely many lifted
terms with weights `w j`. -/
theorem finiteSlice_intertwining_of_descends
    {A B H V K M J : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype M]
    (ρ : A →ₐ[ℂ] B) (S : Finset J) (w : J → B)
    (bT : Module.Basis K ℂ H) (v : M → V) (ψ : M → K → A)
    (P₁ : (H ⊗[ℂ] B) → (H ⊗[ℂ] B)) (P₂ : (V ⊗[ℂ] B) → (V ⊗[ℂ] B)) (D₀ P : B → B)
    (l₁ : A ⊗[ℂ] H → A ⊗[ℂ] H) (l₁' : J → A ⊗[ℂ] H → A ⊗[ℂ] H)
    (l₂ : A ⊗[ℂ] V → A ⊗[ℂ] V) (l₂' : J → A ⊗[ℂ] V → A ⊗[ℂ] V)
    (h₁ : ∃ T : (H ⊗[ℂ] B) →+ (H ⊗[ℂ] B), (∀ x, T x = P₁ x) ∧
      (∀ c x, (TensorProduct.comm ℂ H B) (T ((TensorProduct.comm ℂ H B).symm
          (c • (TensorProduct.comm ℂ H B) x))) =
        D₀ c • (TensorProduct.comm ℂ H B) x + P c • (TensorProduct.comm ℂ H B) (T x)) ∧
      ∀ s, (TensorProduct.comm ℂ H B) (T ((TensorProduct.comm ℂ H B).symm
          (ρ.toLinearMap.rTensor H s))) =
        ρ.toLinearMap.rTensor H (l₁ s) + ∑ j ∈ S, w j • ρ.toLinearMap.rTensor H (l₁' j s))
    (h₂ : ∃ T : (V ⊗[ℂ] B) →+ (V ⊗[ℂ] B), (∀ x, T x = P₂ x) ∧
      (∀ c x, (TensorProduct.comm ℂ V B) (T ((TensorProduct.comm ℂ V B).symm
          (c • (TensorProduct.comm ℂ V B) x))) =
        D₀ c • (TensorProduct.comm ℂ V B) x + P c • (TensorProduct.comm ℂ V B) (T x)) ∧
      ∀ s, (TensorProduct.comm ℂ V B) (T ((TensorProduct.comm ℂ V B).symm
          (ρ.toLinearMap.rTensor V s))) =
        ρ.toLinearMap.rTensor V (l₂ s) + ∑ j ∈ S, w j • ρ.toLinearMap.rTensor V (l₂' j s))
    (hcol : ∀ k, ∃ s : K → A, l₁ (1 ⊗ₜ[ℂ] bT k) = ∑ k', s k' ⊗ₜ[ℂ] bT k' ∧
      l₂ (∑ i, ψ i k ⊗ₜ[ℂ] v i) = ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i)
    (hcol' : ∀ k j, ∃ s : K → A, l₁' j (1 ⊗ₜ[ℂ] bT k) = ∑ k', s k' ⊗ₜ[ℂ] bT k' ∧
      l₂' j (∑ i, ψ i k ⊗ₜ[ℂ] v i) = ∑ i, (∑ k', s k' * ψ i k') ⊗ₜ[ℂ] v i)
    (s t : K → B) (h : P₁ (∑ k, bT k ⊗ₜ[ℂ] s k) = ∑ k, bT k ⊗ₜ[ℂ] t k) :
    P₂ (∑ i, v i ⊗ₜ[ℂ] ∑ k, s k * ρ (ψ i k)) = ∑ i, v i ⊗ₜ[ℂ] ∑ k, t k * ρ (ψ i k) := by
  classical
  obtain ⟨T, hT, hTL, hTc⟩ := h₁
  obtain ⟨U, hU, hUL, hUc⟩ := h₂
  rw [← hU]
  refine finiteSlice_intertwining_of_finite_chain ρ S w bT v ψ D₀ P T U
    (fun k => l₁ (1 ⊗ₜ[ℂ] bT k)) (fun k j => l₁' j (1 ⊗ₜ[ℂ] bT k))
    (fun k => l₂ (∑ i, ψ i k ⊗ₜ[ℂ] v i)) (fun k j => l₂' j (∑ i, ψ i k ⊗ₜ[ℂ] v i))
    hTL hUL hcol hcol' ?_ ?_ s t ((hT _).trans h)
  · intro k
    have h₁ := hTc (1 ⊗ₜ[ℂ] bT k)
    rwa [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
      TensorProduct.comm_symm_tmul] at h₁
  · intro k
    have h₂ := hUc (∑ i, ψ i k ⊗ₜ[ℂ] v i)
    rw [map_sum, map_sum] at h₂
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      TensorProduct.comm_symm_tmul] at h₂
    exact h₂

end HodgeAtoms
