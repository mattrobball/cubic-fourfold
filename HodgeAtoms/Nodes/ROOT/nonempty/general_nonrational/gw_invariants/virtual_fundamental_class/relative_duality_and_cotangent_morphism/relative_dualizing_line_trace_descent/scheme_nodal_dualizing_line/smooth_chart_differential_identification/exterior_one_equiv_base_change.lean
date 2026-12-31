module
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public section
open TensorProduct exteriorPower
open scoped TensorProduct
universe u
namespace HodgeAtoms
theorem exteriorPower_oneEquiv_baseChange {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (V : Type u) [AddCommGroup V] [Module R V] :
    (exteriorPower.oneEquiv B (B ⊗[R] V)).toLinearMap.comp
        (exteriorPower.baseChangeEquiv R V B 1).toLinearMap =
      ((exteriorPower.oneEquiv R V).toLinearMap).baseChange B := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    obtain ⟨v, rfl⟩ := (exteriorPower.oneEquiv R V).symm.surjective x
    rw [exteriorPower.oneEquiv_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul, exteriorPower.oneEquiv_ιMulti,
      LinearMap.baseChange_tmul, LinearEquiv.apply_symm_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]


theorem exteriorPower_oneEquiv_baseChange_inverse {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (V : Type u) [AddCommGroup V] [Module R V] :
    ((exteriorPower.oneEquiv R V).symm.baseChange R B V (⋀[R]^1 V)).trans
        (exteriorPower.baseChangeEquiv R V B 1) =
      (exteriorPower.oneEquiv B (B ⊗[R] V)).symm := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    apply (exteriorPower.oneEquiv B (B ⊗[R] V)).injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.baseChange_tmul, exteriorPower.oneEquiv_symm_apply,
      exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul, exteriorPower.oneEquiv_ιMulti,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end HodgeAtoms
