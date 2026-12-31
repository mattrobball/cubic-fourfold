module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u v

variable {S : Scheme.{u}} {G : Grp (Over S)}

set_option quotPrecheck false

local notation "J" => (yonedaGrp.obj G).singleObjSection.toFunctor

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the action
section functor of the coherent action `⟨B, rfl⟩` is the Grothendieck section functor of
`B` along the unit labels. -/
theorem actionSectionFunctor_eq_grothSectionFunctor
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    [∀ b, IsGroupoid (B.obj b)] :
    actionSectionFunctor ⟨B, rfl⟩ hG = Stack.grothSectionFunctor B J :=
  actionSectionFunctor_mk_eq_grothSectionFunctor B hG

/-- Step of `HodgeAtoms.DmActionRealizesCoherentAction.nonempty_actionMapCell`: the
Grothendieck section functor of `B` along the double-opposite identification is fully
faithful. -/
theorem nonempty_grothSectionFunctor_unopUnop_fullyFaithful
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    [∀ b, IsGroupoid (B.obj b)] :
    Nonempty (Stack.grothSectionFunctor B (unopUnop _)).FullyFaithful :=
  ⟨Stack.grothSectionFunctor_unopUnop_fullyFaithful B⟩

end HodgeAtoms
