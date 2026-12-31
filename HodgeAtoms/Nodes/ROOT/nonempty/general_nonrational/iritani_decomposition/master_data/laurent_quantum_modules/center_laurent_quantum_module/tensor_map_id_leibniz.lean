module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Tensoring a Leibniz linear map with the identity preserves the Leibniz rule. -/
@[blueprint "tensor_map_id_leibniz"]
theorem tensorMapId_leibniz {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] A) (hφ : ∀ f g : A, φ (f * g) = φ f * g + f * φ g)
    (x y : A ⊗[ℂ] B) :
    TensorProduct.map φ LinearMap.id (x * y) =
      TensorProduct.map φ LinearMap.id x * y + x * TensorProduct.map φ LinearMap.id y := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul a' b' =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, hφ a a', TensorProduct.add_tmul,
        zero_mul, mul_zero]
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [map_add, mul_add, add_mul, ih₁, ih₂]
      abel
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [map_add, add_mul, mul_add, ih₁, ih₂]
    abel

end HodgeAtoms
