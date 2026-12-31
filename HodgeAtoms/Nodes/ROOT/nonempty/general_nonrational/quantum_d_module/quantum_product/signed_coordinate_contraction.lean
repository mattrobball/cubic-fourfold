module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace HodgeAtoms

/-- Contract a kernel against two finite coefficient vectors, twisting the
second coefficient according to its crossing with the first basis vector. -/
@[blueprint "signed_coordinate_contraction"]
def signedCoordinateContraction {S J K : Type*} [Ring S] [Fintype J]
    (twist : J → S →+ S) (kernel : J → J → K → S) :
    (J → S) →+ (J → S) →+ (K → S) where
  toFun x :=
    { toFun := fun y k => ∑ i, ∑ j, (x i * twist i (y j)) * kernel i j k
      map_zero' := by
        funext k
        simp
      map_add' := by
        intro y z
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    funext k
    simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro z
    funext k
    simp [add_mul, Finset.sum_add_distrib]

end HodgeAtoms
