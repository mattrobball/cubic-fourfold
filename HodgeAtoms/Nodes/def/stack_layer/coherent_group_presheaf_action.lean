module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Grothendieck.SingleObj

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

/-- A coherent action of a group presheaf on a category-valued pseudofunctor over the same base. -/
@[blueprint "coherent_group_presheaf_action"]
structure CoherentGroupPresheafAction {C : Type u} [Category.{v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{r}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) where
  /-- The pseudofunctor encoding both restrictions and the actions of local sections. -/
  action : LocallyDiscrete
      (Grothendieck (G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{w, z}
  /-- On arrows labelled by the identity section, the action restricts to the original functors. -/
  restrict : G.singleObjSection.toFunctor.toPseudofunctor.comp action = F

end HodgeAtoms
