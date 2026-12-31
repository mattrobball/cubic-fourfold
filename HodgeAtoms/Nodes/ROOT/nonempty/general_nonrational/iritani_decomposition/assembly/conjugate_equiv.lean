module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Bilinear

public section

open scoped TensorProduct

namespace HodgeAtoms

theorem exists_conjugate_decomposition_equiv
    {K A U V W J : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (θ : A ≃ₐ[K] A)
    (Ψ : U ⊗[K] A ≃ₗ[K] (V ⊗[K] A) × (J → W ⊗[K] A))
    (hΨ : ∀ f : A, ∀ y, Ψ ((LinearMap.mulLeft K f).lTensor U y) =
      ((LinearMap.mulLeft K f).lTensor V (Ψ y).1,
       fun j => (LinearMap.mulLeft K f).lTensor W ((Ψ y).2 j))) :
    ∃ Φ : U ⊗[K] A ≃ₗ[K] (V ⊗[K] A) × (J → W ⊗[K] A),
      (∀ f : A, ∀ y, Φ ((LinearMap.mulLeft K f).lTensor U y) =
        ((LinearMap.mulLeft K f).lTensor V (Φ y).1,
         fun j => (LinearMap.mulLeft K f).lTensor W ((Φ y).2 j))) ∧
      ∀ x, Φ (θ.toLinearEquiv.lTensor U x) =
        (θ.toLinearEquiv.lTensor V (Ψ x).1,
         fun j => θ.toLinearEquiv.lTensor W ((Ψ x).2 j)) := by
  have mul (H : Type) [AddCommGroup H] [Module K H] (f : A) (x : H ⊗[K] A) :
      θ.toLinearEquiv.lTensor H ((LinearMap.mulLeft K f).lTensor H x) =
        (LinearMap.mulLeft K (θ f)).lTensor H (θ.toLinearEquiv.lTensor H x) := by
    induction x using TensorProduct.inductionOn with
    | tmul v a =>
      change v ⊗ₜ[K] θ (f * a) = v ⊗ₜ[K] (θ f * θ a)
      rw [map_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  let out : ((V ⊗[K] A) × (J → W ⊗[K] A)) ≃ₗ[K] (V ⊗[K] A) × (J → W ⊗[K] A) :=
    (θ.toLinearEquiv.lTensor V).prodCongr
      (LinearEquiv.piCongrRight fun _ : J => θ.toLinearEquiv.lTensor W)
  let Φ := (θ.toLinearEquiv.lTensor U).symm.trans (Ψ.trans out)
  have h (x : U ⊗[K] A) : Φ (θ.toLinearEquiv.lTensor U x) =
      (θ.toLinearEquiv.lTensor V (Ψ x).1,
       fun j => θ.toLinearEquiv.lTensor W ((Ψ x).2 j)) := by
    change out (Ψ ((θ.toLinearEquiv.lTensor U).symm (θ.toLinearEquiv.lTensor U x))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨Φ, ?_, h⟩
  intro f y
  obtain ⟨a, rfl⟩ := θ.surjective f
  obtain ⟨x, rfl⟩ := (θ.toLinearEquiv.lTensor U).surjective y
  rw [← mul U, h, hΨ, h]
  exact Prod.ext (mul V a _) (funext fun j => mul W a _)

end HodgeAtoms
