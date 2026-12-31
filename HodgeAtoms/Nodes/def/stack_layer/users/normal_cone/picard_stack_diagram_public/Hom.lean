module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Transition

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


/-- Additive morphisms of these diagrams.
This provides the morphism of Picard stack diagrams as a morphism of their underlying
pseudofunctors, with compatibility with the monoidal, symmetric, and transition structures. -/
abbrev Hom (P Q : PicardStackDiagram.{u, v, u', v'} B)
    (hP : P.Transition) (hQ : Q.Transition) :=
  PicardStackMorphism P.diagram Q.diagram P.monoidal Q.monoidal P.symmetric Q.symmetric
    (fun f => hP f) (fun f => hQ f)






end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
