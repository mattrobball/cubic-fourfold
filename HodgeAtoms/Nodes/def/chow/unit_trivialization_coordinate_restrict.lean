module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding

public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms.Chow

/-- The canonical free rank-one trivialization of the unit module reads a restricted regular
function as itself. -/
@[blueprint "unit_trivialization_coordinate_restrict"]
theorem unit_trivialization_coordinate_restrict
    {W : Scheme.{u}} {A U V : W.Opens}
    (i : A ⟶ U) (j : A ⟶ V) (a : Γ(W, V)) :
    AlgebraicGeometry.Scheme.Modules.trivializationCoordinate
      (SheafOfModules.unit W.ringCatSheaf)
      (TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over U)) i
      ((CategoryTheory.ConcreteCategory.hom
        ((AlgebraicGeometry.Scheme.Modules.presheaf
          (SheafOfModules.unit W.ringCatSheaf)).map j.op)) a) =
    ((CategoryTheory.ConcreteCategory.hom (W.presheaf.map j.op)) a) := by
  have h1 := AlgebraicGeometry.Scheme.Modules.trivializationCoordinate_apply
    (SheafOfModules.unit W.ringCatSheaf)
    (TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over U)) i
    ((AlgebraicGeometry.Scheme.Modules.presheaf
      (SheafOfModules.unit W.ringCatSheaf)).map j.op a)
  have h2 := AlgebraicGeometry.Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans
    (SheafOfModules.unit W.ringCatSheaf)
    (CategoryTheory.Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over U)))
  have hτ : TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over U) ≪≫
      CategoryTheory.Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over U)) =
      TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over U) :=
    CategoryTheory.Iso.ext (CategoryTheory.Category.comp_id _)
  have h2' : AlgebraicGeometry.Scheme.Modules.trivializationCoordinateIso
      (SheafOfModules.unit W.ringCatSheaf)
      (TauCeti.SheafOfModules.freePUnitIsoUnit (W.ringCatSheaf.over U)) =
      (CategoryTheory.Iso.refl (SheafOfModules.unit (W.ringCatSheaf.over U))).symm :=
    (congrArg (AlgebraicGeometry.Scheme.Modules.trivializationCoordinateIso
      (SheafOfModules.unit W.ringCatSheaf)) hτ.symm).trans h2
  exact h1.trans (by rw [h2']; rfl)

end HodgeAtoms.Chow
