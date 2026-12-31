module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.PicardStackDiagram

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

/-- A choice of strong monoidal structure for each transition functor. -/
abbrev Transition (P : PicardStackDiagram.{u, v, u', v'} B) :=
  ∀ ⦃X Y : LocallyDiscrete B⦄ (f : X ⟶ Y),
    @Functor.Monoidal (P.diagram.obj X) _ (P.monoidal X)
      (P.diagram.obj Y) _ (P.monoidal Y) (P.diagram.map f).toFunctor







end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
