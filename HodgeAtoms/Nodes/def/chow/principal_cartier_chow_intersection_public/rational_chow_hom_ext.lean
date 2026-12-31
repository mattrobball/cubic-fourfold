module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

/-! # Linear maps out of a rational Chow group -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- A linear map out of a rational Chow group is determined by the integral classes. -/
theorem rationalChow_hom_ext_public {X : StackInGroupoids.{u}} {m : ℤ} {A : Type*} [AddCommGroup A]
    [Module ℚ A] {F G : rationalChowGroup X m →ₗ[ℚ] A}
    (h : ∀ c : ChowGroup X m, F ((1 : ℚ) ⊗ₜ[ℤ] c) = G ((1 : ℚ) ⊗ₜ[ℤ] c)) : F = G := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul q c =>
    have hq : q ⊗ₜ[ℤ] c = q • ((1 : ℚ) ⊗ₜ[ℤ] c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, h c]

end HodgeAtoms.Stack
