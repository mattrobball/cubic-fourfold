module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Comma.Over.Basic

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁

namespace HodgeAtoms.Nodes.def.stack_layer.slice_extension
variable {C : Type u₁} [Category.{v₁} C] {S : C}

/-! ### Step 1: the fibre categories of E(F) -/

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'})

/-- The projection from the Grothendieck construction `∫ᶜ F` to `C`: forget to `Over S`, then to `C`. -/
@[blueprint "HodgeAtoms.Stack.totalProj"]
abbrev totalProj : ∫ᶜ F ⥤ C := Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
