module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Data.Complex.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A decomposition of a scalar extension that commutes with an operator killing the unit
sends constant vectors to vectors killed by the operator, in both directions. -/
theorem lTensor_eq_zero_of_decomposition
    {A V W U J : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] [DecidableEq J]
    (δ : A →ₗ[ℂ] A) (hδ : δ 1 = 0)
    (e : V ⊗[ℂ] A ≃+ (W ⊗[ℂ] A × (J → U ⊗[ℂ] A)))
    (he : ∀ y, e (LinearMap.lTensor V δ y) =
      (LinearMap.lTensor W δ (e y).1, fun j => LinearMap.lTensor U δ ((e y).2 j))) :
    (∀ v : V, LinearMap.lTensor W δ (e (v ⊗ₜ[ℂ] 1)).1 = 0) ∧
    (∀ (v : V) (j : J), LinearMap.lTensor U δ ((e (v ⊗ₜ[ℂ] 1)).2 j) = 0) ∧
    (∀ w : W, LinearMap.lTensor V δ (e.symm (w ⊗ₜ[ℂ] 1, 0)) = 0) ∧
    ∀ (j : J) (u : U), LinearMap.lTensor V δ (e.symm (0, Pi.single j (u ⊗ₜ[ℂ] 1))) = 0 := by
  have h0 (v : V) : LinearMap.lTensor V δ (v ⊗ₜ[ℂ] (1 : A)) = 0 := by
    rw [LinearMap.lTensor_tmul, hδ, TensorProduct.tmul_zero]
  have hs (x : W ⊗[ℂ] A × (J → U ⊗[ℂ] A)) (h1 : LinearMap.lTensor W δ x.1 = 0)
      (h2 : ∀ j, LinearMap.lTensor U δ (x.2 j) = 0) :
      LinearMap.lTensor V δ (e.symm x) = 0 := by
    apply e.injective
    rw [he, e.apply_symm_apply, h1, map_zero]
    exact Prod.ext rfl (funext h2)
  refine ⟨fun v => ?_, fun v j => ?_, fun w => ?_, fun j u => ?_⟩
  · have h := he (v ⊗ₜ[ℂ] 1)
    rw [h0, map_zero] at h
    exact (congrArg Prod.fst h).symm
  · have h := he (v ⊗ₜ[ℂ] 1)
    rw [h0, map_zero] at h
    exact (congrFun (congrArg Prod.snd h) j).symm
  · refine hs _ ?_ fun j => map_zero _
    rw [LinearMap.lTensor_tmul, hδ, TensorProduct.tmul_zero]
  · refine hs _ (map_zero _) fun k => ?_
    by_cases hk : k = j
    · subst hk
      change LinearMap.lTensor U δ (Pi.single (M := fun _ => U ⊗[ℂ] A) k (u ⊗ₜ[ℂ] 1) k) = 0
      rw [Pi.single_eq_same, LinearMap.lTensor_tmul, hδ, TensorProduct.tmul_zero]
    · change LinearMap.lTensor U δ (Pi.single (M := fun _ => U ⊗[ℂ] A) j (u ⊗ₜ[ℂ] 1) k) = 0
      rw [Pi.single_eq_of_ne hk, map_zero]

end HodgeAtoms
