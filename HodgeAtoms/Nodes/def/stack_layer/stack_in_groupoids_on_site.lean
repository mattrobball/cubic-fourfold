module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

@[expose] public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

set_option linter.checkUnivs false in
/-- Stacks in groupoids on a site, with all pseudonatural transformations and modifications. -/
@[blueprint "stack_in_groupoids_on_site"]
abbrev StackInGroupoidsOn {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :=
  Bicategory.InducedBicategory (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (fun F : { F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} //
        (∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) ∧ F.IsStack J } => F.val)

end HodgeAtoms
