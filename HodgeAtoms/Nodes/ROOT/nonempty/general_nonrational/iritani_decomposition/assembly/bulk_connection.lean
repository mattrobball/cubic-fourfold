module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Change of directions for the bulk part of a pullback connection. -/
theorem bulkLinear_connection_transport
    {A H I : Type} [Ring A] [Algebra ℂ A] [AddCommGroup H] [Module ℂ H] [Fintype I]
    (θ : A ≃ₐ[ℂ] A) (z : A) (hz : θ z = z)
    (D : A →ₗ[ℂ] A) (d : I → A →ₗ[ℂ] A) (c : I → ℂ)
    (hd : ∀ a, D (θ a) = θ (∑ i, c i • d i a))
    (s t : (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H))
    (hs : ∀ (r : ℂ) x y, s (r • x) y = r • s x y)
    (ht : ∀ x y, t x y = θ.toLinearEquiv.rTensor H
      (s ((θ.toLinearEquiv.rTensor H).symm x) ((θ.toLinearEquiv.rTensor H).symm y)))
    (u x : H ⊗[ℂ] A) :
    let E := θ.toLinearEquiv.lTensor H
    let S := TensorProduct.comm ℂ H A
    (LinearMap.mulLeft ℂ z ∘ₗ D).lTensor H (E x) +
      S.symm (t (S (D.lTensor H (E u))) (S (E x))) =
    E (∑ i, c i • ((LinearMap.mulLeft ℂ z ∘ₗ d i).lTensor H x +
      S.symm (s (S ((d i).lTensor H u)) (S x)))) := by
  intro E S
  let R := θ.toLinearEquiv.rTensor H
  have swap (v : H ⊗[ℂ] A) : S (E v) = R (S v) := by
    induction v using TensorProduct.inductionOn with
    | tmul => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have deriv (P : A →ₗ[ℂ] A) (p : I → A →ₗ[ℂ] A)
      (h : ∀ a, P (θ a) = θ (∑ i, c i • p i a)) (v : H ⊗[ℂ] A) :
      P.lTensor H (E v) = E (∑ i, c i • (p i).lTensor H v) := by
    induction v using TensorProduct.inductionOn with
    | tmul v a =>
      change v ⊗ₜ[ℂ] P (θ a) = _
      rw [h]
      change E (v ⊗ₜ[ℂ] (∑ i, c i • p i a)) = _
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, LinearMap.lTensor_tmul]
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, ← map_add]
      simp only [map_add, smul_add, Finset.sum_add_distrib]
  have hzD (a : A) : (LinearMap.mulLeft ℂ z ∘ₗ D) (θ a) =
      θ (∑ i, c i • (LinearMap.mulLeft ℂ z ∘ₗ d i) a) := by
    change z * D (θ a) = θ (∑ i, c i • (z * d i a))
    rw [hd, ← hz, ← map_mul, Finset.mul_sum]
    simp only [mul_smul_comm, hz]
  have prod (v : H ⊗[ℂ] A) :
      S.symm (t (S (E v)) (S (E x))) = E (S.symm (s (S v) (S x))) := by
    apply S.injective
    rw [S.apply_symm_apply, ht, swap, swap, swap, S.apply_symm_apply]
    change R (s (R.symm (R (S v))) (R.symm (R (S x)))) = _
    rw [R.symm_apply_apply, R.symm_apply_apply]
  rw [deriv _ (fun i => LinearMap.mulLeft ℂ z ∘ₗ d i) hzD x, deriv D d hd u, prod,
    ← map_add]
  have hsum (v : I → A ⊗[ℂ] H) :
      s (∑ i, v i) (S x) = ∑ i, s (v i) (S x) := map_sum (s.flip (S x)) v _
  apply congrArg E
  simp only [smul_add, Finset.sum_add_distrib]
  apply congrArg (fun v => (∑ i, c i • (LinearMap.mulLeft ℂ z ∘ₗ d i).lTensor H x) + v)
  rw [map_sum S, hsum, map_sum S.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.map_smul, hs, S.symm.map_smul]

end HodgeAtoms
