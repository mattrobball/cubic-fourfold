module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_natural
public import TauCeti.LinearAlgebra.Dual.BaseChange
public section
open TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
theorem zeroExteriorEval_baseChange {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (V Z : Type u) [AddCommGroup V] [Module R V] [AddCommGroup Z] [Module R Z]
    [Module.Finite R (⋀[R]^0 Z)] [Module.Projective R (⋀[R]^0 Z)] :
    (zeroExteriorEval (B ⊗[R] V) (B ⊗[R] Z)).comp
      ((AlgebraTensorModule.distribBaseChange R B (⋀[R]^1 V) (Module.Dual R (⋀[R]^0 Z))).trans
        (TensorProduct.congr (exteriorPower.baseChangeEquiv R V B 1)
          ((TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := B)
              (M := ⋀[R]^0 Z)).trans
            (exteriorPower.baseChangeEquiv R Z B 0).symm.dualMap))).toLinearMap =
      (exteriorPower.baseChangeEquiv R V B 1).toLinearMap.comp ((zeroExteriorEval V Z).baseChange B) := by
  have hgen : (exteriorPower.baseChangeEquiv R Z B 0).symm
      (ιMulti B 0 (fun _ => (0 : B ⊗[R] Z))) = 1 ⊗ₜ[R] (ιMulti R 0 (fun _ => (0 : Z))) := by
    apply (exteriorPower.baseChangeEquiv R Z B 0).injective
    simpa using (exteriorPower.baseChangeEquiv_tmul_ιMulti (R := R) (M := Z) (S := B) (i := 0) 1 (fun _ => (0 : Z))) |>.symm
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul b x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul v ψ =>
      simp [zeroExteriorEval_tmul, TensorProduct.congr_tmul, LinearEquiv.dualMap_apply, hgen,
        TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
        TauCeti.Module.Dual.baseChangeEvaluation_tmul, TensorProduct.tmul_smul]
      exact (LinearMap.map_smul_of_tower (exteriorPower.baseChangeEquiv R V B 1).toLinearMap
        (ψ (ιMulti R 0 (fun _ => (0 : Z)))) (b ⊗ₜ[R] v)).symm
end HodgeAtoms
