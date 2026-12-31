module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_lift
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj TensorProduct

universe u

namespace HodgeAtoms.Offline

/-- The selected real Hodge-circle point lifts, with its existing underlying function, to a
monoid homomorphism into the real points of the selected native Hodge subgroup. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_group_hom"]
def hodgeGroupCirclePointHom
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (hodgeGroup H D).1)) :=
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (hodgeGroup H D).1)).mon
    Circle →* ((Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (hodgeGroup H D).1)).X) := by
  letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (hodgeGroup H D).1)) :=
    ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (hodgeGroup H D).1)).mon
  letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
      (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H))) :=
    ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
      (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H))).mon
  let lift := fun z : Circle => (hodgeGroupCirclePointLift H D z).1
  let inclusionHom := CategoryTheory.IsMonHom.monoidHom
    (((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).map
      (Subobject.arrow (hodgeGroup H D).1)).hom)
    ((Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)))
  let ambientHom : Circle →* ((Spec (CommRingCat.of ℝ)).asOver
      (Spec (CommRingCat.of ℚ)) ⟶
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H))).X) := by
    exact ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ)
      (n := Module.finrank ℚ H) (A := ℝ)).symm.toMonoidHom).comp
      (((Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H)).toGL.toMonoidHom).comp
        (HodgeAtoms.CircleAction.circle_action D))
  have hfactor (z : Circle) : inclusionHom (lift z) = ambientHom z := by
    change (lift z) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
      (Subobject.arrow (hodgeGroup H D).1) = _
    rw [(hodgeGroupCirclePointLift H D z).2]
    rfl
  have hinjective : Function.Injective inclusionHom := by
    intro p q hpq
    change p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
      (Subobject.arrow (hodgeGroup H D).1) =
        q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow (hodgeGroup H D).1) at hpq
    exact (cancel_mono ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
      (Subobject.arrow (hodgeGroup H D).1))).1 hpq
  refine { toFun := lift, map_one' := ?_, map_mul' := ?_ }
  · apply hinjective
    calc
      inclusionHom (lift 1) = ambientHom 1 := hfactor 1
      _ = inclusionHom 1 := by simp
  · intro z w
    apply hinjective
    calc
      inclusionHom (lift (z * w)) = ambientHom (z * w) := hfactor (z * w)
      _ = ambientHom z * ambientHom w := ambientHom.map_mul z w
      _ = inclusionHom (lift z) * inclusionHom (lift w) := by
        rw [← hfactor z, ← hfactor w]
      _ = inclusionHom (lift z * lift w) := (inclusionHom.map_mul (lift z) (lift w)).symm


end HodgeAtoms.Offline

end
