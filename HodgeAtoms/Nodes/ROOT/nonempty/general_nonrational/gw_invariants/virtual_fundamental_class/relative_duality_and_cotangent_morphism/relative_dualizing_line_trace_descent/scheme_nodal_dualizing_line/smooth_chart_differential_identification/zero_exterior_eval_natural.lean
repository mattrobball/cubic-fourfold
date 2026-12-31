module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_kernel_wedge_evaluation
public import Mathlib.Algebra.Ring.Defs
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Dual.Defs
public section
open TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
noncomputable def zeroExteriorEval {A : Type u} [CommRing A] (V Z : Type u)
    [AddCommGroup V] [Module A V] [AddCommGroup Z] [Module A Z] :
    (⋀[A]^1 V) ⊗[A] Module.Dual A (⋀[A]^0 Z) →ₗ[A] (⋀[A]^1 V) :=
  (TensorProduct.rid A (⋀[A]^1 V)).toLinearMap.comp
    (TensorProduct.map LinearMap.id (LinearMap.applyₗ (R := A) (M₂ := A) (ιMulti A 0 (fun _ => (0 : Z)))))
@[simp] theorem zeroExteriorEval_tmul {A : Type u} [CommRing A] (V Z : Type u)
    [AddCommGroup V] [Module A V] [AddCommGroup Z] [Module A Z]
    (v : ⋀[A]^1 V) (ψ : Module.Dual A (⋀[A]^0 Z)) :
    zeroExteriorEval V Z (v ⊗ₜ[A] ψ) = ψ (ιMulti A 0 (fun _ => (0 : Z))) • v := by
  simp [zeroExteriorEval]
theorem zeroExteriorEval_natural {A : Type u} [CommRing A]
    {V W Z Z' : Type u} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    [AddCommGroup Z] [Module A Z] [AddCommGroup Z'] [Module A Z']
    (e₀ : V ≃ₗ[A] W) (e₁ : Z ≃ₗ[A] Z') :
    (zeroExteriorEval W Z').comp
        (TensorProduct.congr (e₀.exteriorPower 1) ((e₁.exteriorPower 0).symm.dualMap)).toLinearMap =
      (e₀.exteriorPower 1).toLinearMap.comp (zeroExteriorEval V Z) := by
  have hgen : (e₁.exteriorPower 0) (ιMulti A 0 (fun _ => (0 : Z))) = ιMulti A 0 (fun _ => (0 : Z')) := by
    rw [LinearEquiv.exteriorPower_apply_ιMulti]
    congr 1
    funext i
    exact Fin.elim0 i
  have hz : (e₁.exteriorPower 0).symm (ιMulti A 0 (fun _ => (0 : Z'))) = ιMulti A 0 (fun _ => (0 : Z)) := by
    rw [← hgen, LinearEquiv.symm_apply_apply]
  have hf : (e₁.symm ∘ (fun _ : Fin 0 => (0 : Z'))) = (fun _ : Fin 0 => (0 : Z)) := by
    funext i
    exact Fin.elim0 i
  apply TensorProduct.ext'
  intro x ψ
  simp [zeroExteriorEval, TensorProduct.congr_tmul, LinearEquiv.dualMap_apply, hz, hf]
end HodgeAtoms
