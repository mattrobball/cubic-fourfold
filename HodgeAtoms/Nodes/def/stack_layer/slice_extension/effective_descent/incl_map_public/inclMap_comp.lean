module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Comparison

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

section
variable {T : C} {g : T ⟶ S} {x x' x'' : F.obj ⟨op (Over.mk g)⟩}


@[simp, reassoc] lemma inclMap_comp (u : x ⟶ x') (u' : x' ⟶ x'') :
    ((inclFibre _ _).map (u ≫ u')) = (((inclFibre _ _).map u) ≫ ((inclFibre _ _).map u') : (SliceExtension.mk g x) ⟶ _) :=
  (inclFibre T g).map_comp u u'


end

end Comparison

end HodgeAtoms.Stack
