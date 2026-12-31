module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
public import Mathlib.LinearAlgebra.TensorProduct.Tower

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- Work in the cohomology model of the Fourier projections while computing
the covariant derivatives in the cochain model of the admissible parameters. -/
theorem finiteSlice_connection_conjugate
    {B H V : Type} [Ring B] [Algebra ℂ B] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] (e : H ≃ₗ[ℂ] V)
    (D S : B → B) (U : B ⊗[ℂ] H → B ⊗[ℂ] H)
    (hU : ∀ x y, U (x + y) = U x + U y)
    (sU : ∀ a x, U (a • x) = D a • x + S a • U x) :
    ∃ T : B ⊗[ℂ] V → B ⊗[ℂ] V,
      (∀ x y, T (x + y) = T x + T y) ∧
      (∀ a x, T (a • x) = D a • x + S a • T x) ∧
      (∀ (c : B →ₗ[ℂ] ℂ) x, tensorCoefficient LinearMap.id c
          ((TensorProduct.comm ℂ V B).symm (T (e.baseChange ℂ B H V x))) =
        tensorCoefficient e.toLinearMap c ((TensorProduct.comm ℂ H B).symm (U x))) ∧
      ∀ x y, T (e.baseChange ℂ B H V x) = e.baseChange ℂ B H V y ↔ U x = y := by
  let E := e.baseChange ℂ B H V
  have coeff (c : B →ₗ[ℂ] ℂ) (x : B ⊗[ℂ] H) :
      tensorCoefficient LinearMap.id c ((TensorProduct.comm ℂ V B).symm (E x)) =
        tensorCoefficient e.toLinearMap c ((TensorProduct.comm ℂ H B).symm x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [E, LinearEquiv.baseChange_tmul, TensorProduct.comm_symm_tmul,
        tensorCoefficient_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨fun x => E (U (E.symm x)), ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [map_add, hU]
  · intro a x
    simp only [map_smul, sU, map_add, LinearEquiv.apply_symm_apply]
  · intro c x
    change tensorCoefficient LinearMap.id c ((TensorProduct.comm ℂ V B).symm (E (U (E.symm (E x))))) = _
    rw [LinearEquiv.symm_apply_apply, coeff]
  · intro x y
    change E (U (E.symm (E x))) = E y ↔ _
    rw [LinearEquiv.symm_apply_apply, E.injective.eq_iff]

end HodgeAtoms
