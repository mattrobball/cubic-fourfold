module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Transition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow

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


end PicardStackDiagram

section QuotientRestriction

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

set_option warn.classDefReducibility false in
/-- The monoidal structures of the restriction functors of the quotient of the arrow.
The definition is semireducible so elaboration can compare specializations by
matching their truncation arrows. -/
def quotientPicardRestriction (d : Arrow (Sheaf J AddCommGrpCat.{w})) :
    (PicardStackDiagram.ofArrow J d).Transition :=
  fun _ _ f => Classical.choose ((Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (abelianQuotientStack_picardStructure J d.left d.right d.hom)))).2
    f.as.unop)

end QuotientRestriction

end HodgeAtoms.Stack
