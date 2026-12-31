module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.PicardStackDiagram
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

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



/-- Restrict the diagram along a functor. -/
abbrev reindex {B' : Type*} [Category* B'] (k : B' ⥤ B)
    (P : PicardStackDiagram.{u, v, u', v'} B) :
    PicardStackDiagram B' where
  diagram := k.toPseudofunctor.comp P.diagram
  monoidal X := P.monoidal (k.toPseudofunctor.obj X)
  symmetric X := P.symmetric (k.toPseudofunctor.obj X)





end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
