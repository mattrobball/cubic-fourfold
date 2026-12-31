module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Algebra.Category.Ring.Basic

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Applying the unit of sheafification at `Y` to a section, transporting the result
to the sheafification at `X` along an equality `X = Y`, and applying the inverse
sheafification unit at `X` gives a section heterogeneous-equal to the original. -/
@[blueprint "iso_sheafify_inv_cast_hom_heq"]
theorem isoSheafify_inv_cast_hom_heq.{v, w, u₁} {C : Type u₁} [Category.{v} C]
    {J : GrothendieckTopology C} [HasWeakSheafify J RingCat.{w}]
    {P : Cᵒᵖ ⥤ RingCat.{w}} (hP : Presheaf.IsSheaf J P)
    {X Y : Cᵒᵖ} (h : X = Y) (s : ↑(P.obj Y)) :
    HEq ((isoSheafify J hP).inv.app X
      (cast (congrArg (fun Z => ((sheafify J P).obj Z : Type w)) h.symm)
        ((isoSheafify J hP).hom.app Y s))) s := by
  cases h
  apply heq_of_eq
  exact CategoryTheory.Iso.hom_inv_id_app_apply (isoSheafify J hP) X s

/-- Applying the unit of sheafification at `Y` to a section, transporting the result
to the sheafification at `X` along an equality `X = Y`, and applying the inverse
sheafification unit at `X` gives the transport of the section to `X`. -/
theorem isoSheafify_inv_cast_hom_apply.{v, w, u₁} {C : Type u₁} [Category.{v} C]
    {J : GrothendieckTopology C} [HasWeakSheafify J RingCat.{w}]
    {P : Cᵒᵖ ⥤ RingCat.{w}} (hP : Presheaf.IsSheaf J P)
    {X Y : Cᵒᵖ} (h : X = Y) (s : ↑(P.obj Y)) :
    (isoSheafify J hP).inv.app X
      (cast (congrArg (fun Z => ((sheafify J P).obj Z : Type w)) h.symm)
        ((isoSheafify J hP).hom.app Y s)) =
    cast (congrArg (fun Z => ((P.obj Z) : Type w)) h.symm) s := by
  cases h
  exact CategoryTheory.Iso.hom_inv_id_app_apply (isoSheafify J hP) X s

end HodgeAtoms.Stack
