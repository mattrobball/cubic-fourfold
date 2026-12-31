module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.id
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom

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





/-- An additive diagram morphism is an equivalence when it has a two-sided additive
inverse up to invertible monoidal modifications. -/
def IsEquivalence {P Q : PicardStackDiagram.{u, v, u', v'} B}
    {hP : P.Transition} {hQ : Q.Transition} (f : P.Hom Q hP hQ) : Prop :=
  ∃ g : Q.Hom P hQ hP, (f.comp g).IsIsomorphic PicardStackMorphism.id ∧
    (g.comp f).IsIsomorphic PicardStackMorphism.id



end PicardStackDiagram

section QuotientRestriction



end QuotientRestriction

end HodgeAtoms.Stack
