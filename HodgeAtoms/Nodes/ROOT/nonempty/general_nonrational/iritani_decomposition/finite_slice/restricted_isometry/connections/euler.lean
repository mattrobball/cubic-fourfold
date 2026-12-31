module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Analysis.Complex.Basic

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- The source family is a basis. Both grading operators are additive and satisfy the same left Leibniz rule. On each source basis vector and the corresponding target column they are the same weighted combination of scalar multiplication, one divisor direction and the bulk directions. -/
@[blueprint "HodgeAtoms.finiteSliceEulerColumns"]
def finiteSliceEulerColumns
    {A H V K L J Ξ : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (b : K → H) (v : L → V) (ψ : L → K → A)
    (B : J → H ⊗[ℂ] A → H ⊗[ℂ] A) (C : J → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (D : Ξ → H ⊗[ℂ] A → H ⊗[ℂ] A) (E : Ξ → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (Z : H ⊗[ℂ] A → H ⊗[ℂ] A) (Y : V ⊗[ℂ] A → V ⊗[ℂ] A) : Prop :=
  let e := TensorProduct.comm ℂ H A
  let f := TensorProduct.comm ℂ V A
  let M (x : A) := LinearMap.lTensor H (LinearMap.mulLeft ℂ x)
  let N (x : A) := LinearMap.lTensor V (LinearMap.mulLeft ℂ x)
  ∃ (β : Module.Basis K ℂ H) (ξ : Ξ) (w : J → A) (a : K → A) (δ : A → A)
      (T : H ⊗[ℂ] A →+ H ⊗[ℂ] A) (U : V ⊗[ℂ] A →+ V ⊗[ℂ] A),
    (∀ k, β k = b k) ∧ (∀ x, T x = Z x) ∧ (∀ y, U y = Y y) ∧
    (∀ c x, e (T (e.symm (c • e x))) = δ c • e x + c • e (T x)) ∧
    (∀ c y, f (U (f.symm (c • f y))) = δ c • f y + c • f (U y)) ∧
    (∀ k, let x := b k ⊗ₜ[ℂ] (1 : A)
          Z x = M (a k) x - D ξ x - ∑ j, M (w j) (B j x)) ∧
    (∀ k, let y := ∑ i, v i ⊗ₜ[ℂ] ψ i k
          Y y = N (a k) y - E ξ y - ∑ j, N (w j) (C j y))

end HodgeAtoms
