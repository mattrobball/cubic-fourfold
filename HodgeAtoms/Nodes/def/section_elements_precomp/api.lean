module

public import HodgeAtoms.Nodes.«def».section_elements_precomp
import all HodgeAtoms.Nodes.«def».section_elements_precomp

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v₁ v₂ u₁ u₂

/-- Unfolding equation for `sectionElementsPrecomp` as an explicit functor into `P.Elements`. -/
theorem sectionElementsPrecomp_def {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (projection : C ⥤ D) (P : D ⥤ Type w) (s : (projection ⋙ P).sections) :
    sectionElementsPrecomp projection P s =
      { obj := fun y => P.elementsMk (projection.obj y) (s.val y)
        map := fun f => Functor.Elements.homMk (projection.map f) (s.property f) } := by
  rfl

/-- Action of `sectionElementsPrecomp` on objects. -/
@[simp]
theorem sectionElementsPrecomp_obj {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (projection : C ⥤ D) (P : D ⥤ Type w) (s : (projection ⋙ P).sections) (y : C) :
    (sectionElementsPrecomp projection P s).obj y =
      P.elementsMk (projection.obj y) (s.val y) := by
  rfl

end HodgeAtoms.Stack
