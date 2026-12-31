module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Stalks

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w u

namespace HodgeAtoms

/-- For a presheaf `F` on `X`, the germ map at `x ∈ U` followed by the inverse of the
canonical stalk isomorphism induced by `y = x` is the germ map at `y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.birational_principal_divisor_pushforward.germ_point_transport"]
theorem HodgeAtoms.germ_point_transport {C : Type u} [Category.{w} C]
    [HasColimitsOfSize.{w, w} C] {X : TopCat.{w}} (F : X.Presheaf C)
    (U : Opens X) (x y : X) (hyx : y = x) (hxU : x ∈ U) :
    TopCat.Presheaf.germ (C := C) (X := X) F U x hxU ≫
        (eqToIso (congrArg (TopCat.Presheaf.stalk (C := C) (X := X) F) hyx)).inv =
      TopCat.Presheaf.germ (C := C) (X := X) F U y
        (Eq.mp (congrArg (fun z : X => z ∈ U) hyx.symm) hxU) := by
  subst y
  simp
end HodgeAtoms
