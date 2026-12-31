module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Transition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindex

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




/-- Restrict the chosen strong monoidal transition structures along a functor. -/
abbrev reindexTransition {B' : Type*} [Category* B'] (k : B' ⥤ B)
    {P : PicardStackDiagram.{u, v, u', v'} B} (hP : P.Transition) :
    (P.reindex k).Transition :=
  fun {_ _} f => hP (k.toPseudofunctor.map f)




end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
