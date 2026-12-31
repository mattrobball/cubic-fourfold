module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.Algebra.Module.GradedModule.Internal

public section

open DirectSum

namespace HodgeAtoms

/-- The inverse of a homogeneous unit endomorphism is homogeneous of the same degree. -/
@[blueprint "homogeneous_unit_inverse"]
theorem homogeneous_ringInverse {ι M R : Type*} [DecidableEq ι] [AddGroup ι]
    [Semiring R] [AddCommGroup M] [Module R M]
    {ℳ : ι → AddSubgroup M} [DirectSum.Decomposition ℳ]
    {f : Module.End R M} (hf : LinearMap.IsHomogeneous f ℳ ℳ 0) (hu : IsUnit f) :
    LinearMap.IsHomogeneous (Ring.inverse f) ℳ ℳ 0 := by
  obtain ⟨u, rfl⟩ := hu
  rw [Ring.inverse_unit]
  let e : M ≃ₗ[R] M :=
    { toLinearMap := (u : Module.End R M)
      invFun := (↑u⁻¹ : Module.End R M)
      left_inv := fun x => by
        have h1 := congrArg (fun f : Module.End R M => f x) (Units.inv_mul u)
        simpa only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.toFun_eq_coe] using h1
      right_inv := fun x => by
        have h1 := congrArg (fun f : Module.End R M => f x) (Units.mul_inv u)
        simpa only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.toFun_eq_coe] using h1 }
  have hmap : (↑e.symm : Module.End R M) = ↑u⁻¹ := rfl
  have h := LinearMap.IsHomogeneous.linearEquiv_symm (e := e) (by exact hf)
  rw [hmap] at h
  exact h

end HodgeAtoms
