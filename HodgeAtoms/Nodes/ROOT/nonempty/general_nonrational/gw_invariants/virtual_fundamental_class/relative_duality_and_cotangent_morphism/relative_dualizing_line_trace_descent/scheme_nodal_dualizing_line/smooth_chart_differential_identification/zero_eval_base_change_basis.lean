module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_exterior_eval_base_change_lid
public import Mathlib.Algebra.Ring.Defs
public section
open CategoryTheory TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem zero_eval_baseChange_basis {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (V Z X Y : Type u) [AddCommGroup V] [Module R V] [AddCommGroup Z] [Module R Z]
    [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
    [Module.Finite R (⋀[R]^0 Z)] [Module.Projective R (⋀[R]^0 Z)]
    (e0 : B ⊗[R] V ≃ₗ[B] X) (e1 : B ⊗[R] Z ≃ₗ[B] Y) :
    let bc := (AlgebraTensorModule.distribBaseChange R B (⋀[R]^1 V) (Module.Dual R (⋀[R]^0 Z))).trans
      (TensorProduct.congr (exteriorPower.baseChangeEquiv R V B 1)
        (Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[R]^0 Z) R ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[R] (⋀[R]^0 Z)))
            ((lidEquivBC (A := R) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv R Z B 0) (LinearEquiv.refl B B)))
    let c := TensorProduct.congr (e0.exteriorPower 1) ((e1.exteriorPower 0).symm.dualMap)
    let out := (e0.exteriorPower 1).symm.toLinearMap.comp (zeroExteriorEval X Y)
    out.comp (bc.trans c).toLinearMap =
      (exteriorPower.baseChangeEquiv R V B 1).toLinearMap.comp ((zeroExteriorEval V Z).baseChange B) := by
  intro bc c out
  have hc : out.comp c.toLinearMap = zeroExteriorEval (B ⊗[R] V) (B ⊗[R] Z) := by
    have hz := zeroExteriorEval_natural e0 e1
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun k => k x) hz
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    dsimp only [out]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hx, LinearEquiv.symm_apply_apply]
  have hb := zeroExteriorEval_baseChange_lid (R := R) (B := B) V Z
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun k => k (bc x)) hc
  have hy := congrArg (fun k => k x) hb
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply] using hx.trans hy
end HodgeAtoms
