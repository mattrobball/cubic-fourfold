module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Tactic

@[expose] public section

namespace HodgeAtoms

/-- The degree identity propagated along a surface family forces ambientness
on a fiber where the primitive rational Hodge pairing is positive. -/
@[blueprint "ambient_of_surface_degrees"]
theorem ambientOfSurfaceDegrees
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (pair : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (Q : Submodule ℚ V)
    (symmetric : ∀ v w, pair v w = pair w v)
    {h z : V} (hh : h ∈ Q) (hz : z ∈ Q) (norm : pair h h = 3)
    (positive : ∀ v ∈ Q, pair v h = 0 → v ≠ 0 → 0 < pair v v)
    (degreeIdentity : 3 * pair z z = (pair z h) ^ 2) :
    z = (pair z h / 3) • h := by
  let t := pair z h / 3
  let p := z - t • h
  have hpQ : p ∈ Q := Q.sub_mem hz (Q.smul_mem t hh)
  have hph : pair p h = 0 := by
    simp [p, t, norm, smul_eq_mul]
  have hpp : pair p p = 0 := by
    calc
      pair p p = pair p z - t * pair p h := by
        change pair p (z - t • h) = _
        simp [smul_eq_mul]
      _ = pair z z - t * pair z h := by
        rw [hph, mul_zero, sub_zero]
        simp [p, symmetric h z, smul_eq_mul]
      _ = 0 := by
        dsimp [t]
        linarith [degreeIdentity]
  by_contra hne
  have hp : p ≠ 0 := fun hzero => hne (sub_eq_zero.mp hzero)
  exact (ne_of_gt (positive p hpQ hph hp)) hpp

end HodgeAtoms
