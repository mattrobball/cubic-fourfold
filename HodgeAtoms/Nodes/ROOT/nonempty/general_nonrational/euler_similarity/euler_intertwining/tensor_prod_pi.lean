module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Pi

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- For a (not necessarily commutative) `K`-algebra `R` and `K`-modules `M₁`, `M₂`,
`R ⊗[K] (M₁ × (Fin n → M₂))` is canonically `R`-linearly equivalent to
`(R ⊗[K] M₁) × (Fin n → R ⊗[K] M₂)`. -/
noncomputable def tensorProdPiEquiv {K : Type*} [CommSemiring K]
    (R : Type*) [Ring R] [Algebra K R]
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (n : ℕ) :
    R ⊗[K] (M₁ × (Fin n → M₂)) ≃ₗ[R] (R ⊗[K] M₁) × (Fin n → R ⊗[K] M₂) :=
  let eC : R ⊗[K] (M₁ × (Fin n → M₂)) ≃ₗ[K] (R ⊗[K] M₁) × (Fin n → R ⊗[K] M₂) :=
    (TensorProduct.prodRight K K R M₁ (Fin n → M₂)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl K _)
        (TensorProduct.piRight K K R (fun _ : Fin n => M₂)))
  { toFun := eC
    map_add' := eC.map_add'
    map_smul' := fun r x => by
      induction x using TensorProduct.inductionOn with
      | tmul a m =>
        ext
        · simp [eC, TensorProduct.smul_tmul', smul_eq_mul]
        · simp [eC, TensorProduct.smul_tmul', smul_eq_mul]
      | add x y hx hy =>
        simp [smul_add, map_add, hx, hy]
    invFun := eC.symm
    left_inv := eC.left_inv
    right_inv := eC.right_inv }

/-- `tensorProdPiEquiv` acts on pure tensors by distributing `r ⊗ₜ (m₁, f)` to
`(r ⊗ₜ m₁, fun j => r ⊗ₜ f j)`. -/
theorem tensorProdPiEquiv_tmul {K : Type*} [CommSemiring K]
    (R : Type*) [Ring R] [Algebra K R]
    (M₁ M₂ : Type*) [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (n : ℕ) (r : R) (m₁ : M₁) (f : Fin n → M₂) :
    tensorProdPiEquiv R M₁ M₂ n (r ⊗ₜ[K] (m₁, f)) =
      (r ⊗ₜ[K] m₁, fun j => r ⊗ₜ[K] f j) := by
  ext <;> simp [tensorProdPiEquiv]

end HodgeAtoms
