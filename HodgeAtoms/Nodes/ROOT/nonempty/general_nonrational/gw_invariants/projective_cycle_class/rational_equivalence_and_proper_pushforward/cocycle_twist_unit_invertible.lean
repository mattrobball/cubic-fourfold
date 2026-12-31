module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.Modules.CocycleTwist
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- Gluing copies of the structure sheaf along an invertible cocycle gives an invertible module. -/
@[blueprint "cocycle_twist_unit_invertible"]
theorem cocycleTwistUnitInvertible {X : Scheme.{u}} {ι : Type}
    (U : ι → X.Opens) (c : Scheme.Modules.Cocycle U)
    (hU : TopologicalSpace.IsOpenCover U) :
    TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf)
      (Scheme.Modules.twist (SheafOfModules.unit X.ringCatSheaf) c) := by
  refine (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
    (X := X)).2 ⟨ULift.{u} ι, fun i => U i.down, ?_, ?_⟩
  · change (⨆ i : ULift.{u} ι, U i.down) = ⊤
    apply TopologicalSpace.IsOpenCover.mk
    rw [iSup_ulift]
    exact hU.iSup_eq_top
  · intro i
    exact ⟨(Scheme.Modules.restrictUnitIso (U i.down).ι).symm.trans
      (Scheme.Modules.twistRestrictIso (SheafOfModules.unit X.ringCatSheaf) c i.down).symm⟩

end HodgeAtoms
