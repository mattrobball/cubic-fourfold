module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Group.Units.Hom

public noncomputable section

namespace HodgeAtoms

/-- The `Ring.inverse` of the underlying element of a central unit is the underlying
element of its inverse. -/
theorem seidelCenterUnit_ringInverse_val {R : Type} [CommRing R] (w : (Subring.center R)ˣ) :
    Ring.inverse w.val.val = w.inv.val := by
  let φ : Subring.center R →* R := (Subring.center R).subtype
  have hφu : ((Units.map φ w) : Rˣ).val = w.val.val := rfl
  calc
    Ring.inverse w.val.val
        = Ring.inverse ((Units.map φ w).val) := congrArg Ring.inverse hφu.symm
    _ = ((Units.map φ w)⁻¹ : Rˣ).val := Ring.inverse_unit _
    _ = w.inv.val := by
        rw [← map_inv (Units.map φ) w]
        rfl

end HodgeAtoms

