module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_det_iso_base_change_roof
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
theorem zeroExteriorEval_baseChange_lid {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (V Z : Type u) [AddCommGroup V] [Module R V] [AddCommGroup Z] [Module R Z]
    [Module.Finite R (⋀[R]^0 Z)] [Module.Projective R (⋀[R]^0 Z)] :
    (zeroExteriorEval (B ⊗[R] V) (B ⊗[R] Z)).comp
      ((AlgebraTensorModule.distribBaseChange R B (⋀[R]^1 V) (Module.Dual R (⋀[R]^0 Z))).trans
        (TensorProduct.congr (exteriorPower.baseChangeEquiv R V B 1)
          (Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[R]^0 Z) R ≪≫ₗ
            LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[R] (⋀[R]^0 Z)))
              ((lidEquivBC (A := R) (B := B)).toLinearEquiv) ≪≫ₗ
            LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv R Z B 0)
              (LinearEquiv.refl B B)))).toLinearMap =
      (exteriorPower.baseChangeEquiv R V B 1).toLinearMap.comp ((zeroExteriorEval V Z).baseChange B) := by
  have hdual : (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := B)
      (M := ⋀[R]^0 Z)).trans (exteriorPower.baseChangeEquiv R Z B 0).symm.dualMap =
      Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[R]^0 Z) R ≪≫ₗ
        LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[R] (⋀[R]^0 Z)))
          ((lidEquivBC (A := R) (B := B)).toLinearEquiv) ≪≫ₗ
        LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv R Z B 0) (LinearEquiv.refl B B) := by
    apply LinearEquiv.ext
    intro z
    apply LinearMap.ext
    intro w
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
      LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, LinearEquiv.refl_symm]
    exact baseChangeEvaluationEquiv_eq_lidEquivBC_public _ z ((exteriorPower.baseChangeEquiv R Z B 0).symm w)
  rw [← hdual]
  exact zeroExteriorEval_baseChange V Z
end HodgeAtoms
