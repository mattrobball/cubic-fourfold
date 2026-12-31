module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stackification
public import HodgeAtoms.Nodes.def.stack_layer.bicategorical_colimit
public import Mathlib.CategoryTheory.Limits.Types.Filtered

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms


variable {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
variable {J : GrothendieckTopology C}
variable {D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J}






/-- A pseudococone on a filtered diagram of stacks in groupoids is the filtered
bicolimit cocone when its legs are the stage inclusions of the objectwise filtered
bicolimit followed by stackification, and the cocone is a bicolimit. -/
def IsFilteredStackBicolimit
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {I : Type z} [Category.{w} I] [IsFiltered I]
    (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J)
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {hQ : ∀ U : Cᵒᵖ, IsGroupoid (Q.obj ⟨U⟩)}
    (S : Stackification J Q hQ)
    (stageIncl : ∀ i : I, (D.obj ⟨i⟩).val ⟶ Q)
    (p : BicategoricalCocone D S.stack) : Prop :=
  (∀ i, (p.leg i).hom = stageIncl i ≫ S.η) ∧ p.IsBicolimit


end HodgeAtoms
