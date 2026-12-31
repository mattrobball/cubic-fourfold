module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.ULift

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

universe v u

/-- Lift the carrier of a commutative ring and transport its homomorphisms along the
canonical ring equivalences. -/
@[blueprint "comm_ring_universe_lift"]
def commRingUniverseLift : CommRingCat.{u} ⥤ CommRingCat.{max u v} where
  obj R := CommRingCat.of (ULift.{v} R)
  map f := CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

end HodgeAtoms
