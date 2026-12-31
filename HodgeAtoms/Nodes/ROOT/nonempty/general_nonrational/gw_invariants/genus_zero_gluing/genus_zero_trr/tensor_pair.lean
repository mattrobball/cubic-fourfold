module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Lift

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A bilinear pairing identity with an ordered product can be tested on integral inputs. -/
@[blueprint "HodgeAtoms.trrTensor_pair"]
theorem trrTensor_pair {X Y Z H : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module ℚ Z] [Ring H] [Algebra ℚ H]
    (B : ℚ ⊗[ℤ] X →ₗ[ℚ] ℚ ⊗[ℤ] Y →ₗ[ℚ] Z) (e : Z →ₗ[ℚ] ℚ)
    (f : ℚ ⊗[ℤ] X →ₗ[ℚ] H) (g : ℚ ⊗[ℤ] Y →ₗ[ℚ] H) (t : H →ₗ[ℚ] ℚ) (A : H)
    (h : ∀ x y, e (B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y)) = t (f (1 ⊗ₜ[ℤ] x) * A * g (1 ⊗ₜ[ℤ] y)))
    (x : ℚ ⊗[ℤ] X) (y : ℚ ⊗[ℤ] Y) : e (B x y) = t (f x * A * g y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, add_mul, map_add, hx, hz]
  | tmul a x =>
    rw [show a ⊗ₜ[ℤ] x = a • ((1 : ℚ) ⊗ₜ[ℤ] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul]
    apply congrArg (a • ·)
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, map_add, mul_add, map_add, hy, hz]
    | tmul b y =>
      rw [show b ⊗ₜ[ℤ] y = b • ((1 : ℚ) ⊗ₜ[ℤ] y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, map_smul, map_smul, mul_smul_comm, map_smul, h]

end HodgeAtoms
