module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Outer tensor factor: tensoring a Leibniz linear map on a commutative
`ℂ`-algebra with the identity on a possibly noncommutative `ℂ`-algebra
preserves the Leibniz rule, keeping the order of multiplication in the
outer factor. -/
@[blueprint "tensor_map_id_outer_leibniz"]
theorem tensorMapIdOuter_leibniz {X B : Type} [CommRing X] [Algebra ℂ X]
    [Ring B] [Algebra ℂ B]
    (δ : X →ₗ[ℂ] X) (hδ : ∀ f g : X, δ (f * g) = δ f * g + f * δ g)
    (x y : X ⊗[ℂ] B) :
    TensorProduct.map δ LinearMap.id (x * y) =
      TensorProduct.map δ LinearMap.id x * y + x * TensorProduct.map δ LinearMap.id y := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul a' b' =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, hδ a a', TensorProduct.add_tmul,
        zero_mul, mul_zero]
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [map_add, mul_add, add_mul, ih₁, ih₂]
      abel
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [map_add, add_mul, mul_add, ih₁, ih₂]
    abel

end HodgeAtoms
