module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.PicardStackDiagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v u' v' w

section QuotientStructures

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]




end QuotientStructures


namespace PicardStackDiagram

variable {B : Type u} [Category.{v} B]






variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type u')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type u')]

open Opposite in
/-- The additive diagram of the quotient stack of an arrow of abelian sheaves. -/
abbrev ofArrow (d : Arrow (Sheaf J AddCommGrpCat.{u'})) :=
  (⟨abelianQuotientStack J d.left d.right d.hom, quotientPicardMonoidal J d,
    quotientPicardSymmetric J d⟩ :
    PicardStackDiagram Cᵒᵖ)

end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
