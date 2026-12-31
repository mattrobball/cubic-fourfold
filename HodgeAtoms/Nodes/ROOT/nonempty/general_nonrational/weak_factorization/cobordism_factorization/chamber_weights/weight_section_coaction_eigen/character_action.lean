module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_section_coaction_eigen.retraction

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- If `κ : M ⊗ H ≃ N` sends `s ⊗ z` to `τ z • ψ s`, where `eΓ : B ⊗ H ≃ C` identifies the
scalars with `b ⊗ 1 ↦ σ b` and `1 ⊗ z ↦ τ z` and `ψ` is `σ`-semilinear, then `κ.symm`
turns scalar multiplication by `C` into the action of `B ⊗ H` on `M ⊗ H`. -/
theorem symm_smul_eq_tensorActLin {R B H C M N : Type} [CommRing R] [CommRing B] [CommRing H]
    [CommRing C] [Algebra R B] [Algebra R H]
    [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M] [SMulCommClass R B M]
    [AddCommGroup N] [Module C N] [Module R N]
    (eΓ : (B ⊗[R] H) ≃+* C) (τ : H → C) {σ : B →+* C} (ψ : M →ₛₗ[σ] N)
    (heB : ∀ b : B, eΓ (b ⊗ₜ[R] 1) = σ b) (heH : ∀ z : H, eΓ (1 ⊗ₜ[R] z) = τ z)
    (κ : (M ⊗[R] H) ≃ₗ[R] N) (hκ : ∀ (s : M) (z : H), κ (s ⊗ₜ[R] z) = τ z • ψ s)
    (c : C) (n : N) : κ.symm (c • n) = tensorActLin (eΓ.symm c) (κ.symm n) := by
  have he1 : ∀ (b : B) (z : H), eΓ (b ⊗ₜ[R] z) = σ b * τ z := by
    intro b z
    rw [← heB, ← heH, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hτ : ∀ z z' : H, τ (z * z') = τ z * τ z' := by
    intro z z'
    rw [← heH, ← heH, ← heH, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have key : ∀ (w : B ⊗[R] H) (y : M ⊗[R] H), κ.symm (eΓ w • κ y) = tensorActLin w y := by
    intro w y
    induction y using TensorProduct.inductionOn with
    | tmul s z' =>
      induction w using TensorProduct.inductionOn with
      | tmul b z =>
        apply (LinearEquiv.symm_apply_eq κ).mpr
        rw [tensorActLin_tmul_apply, hκ (b • s) (z * z'), hκ s z', he1, map_smulₛₗ, hτ,
          smul_smul, smul_smul]
        congr 1
        ring
      | add w1 w2 ih1 ih2 =>
        simp only [map_add, LinearMap.add_apply, add_smul, ih1, ih2]
    | add y1 y2 ih1 ih2 =>
      simp only [map_add, smul_add, ih1, ih2]
  have h := key (eΓ.symm c) (κ.symm n)
  rwa [eΓ.apply_symm_apply, LinearEquiv.apply_symm_apply] at h

end HodgeAtoms
