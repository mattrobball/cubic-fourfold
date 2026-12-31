module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks_public.IsFilteredStackBicolimit

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C]

/-- The underlying pseudofunctor of a stack on a site. -/
abbrev stackUnderlying (J : GrothendieckTopology C) :
    StackInGroupoidsOn.{u, v, w, z} J ⥤ᵖ (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) :=
  Bicategory.InducedBicategory.forget.toPseudofunctor

/-- A pointwise bicolimit of a filtered diagram, together with its stackification
and the bicolimit cocone of stacks. -/
@[blueprint "pointwise_stack_bicolimit"]
structure PointwiseStackBicolimit (J : GrothendieckTopology C)
    {I : Type z} [Category.{w} I] [IsFiltered I]
    (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn.{u, v, w, z} J) where
  pointwise : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}
  isGroupoid (U : Cᵒᵖ) : IsGroupoid (pointwise.obj ⟨U⟩)
  pointwiseCocone : BicategoricalCocone (D.comp (stackUnderlying J)) pointwise
  eval_isBicolimit (U : Cᵒᵖ) :
    ∃ p : BicategoricalCocone
        ((D.comp (stackUnderlying J)).comp (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{w, z} ⟨U⟩))
        (pointwise.obj ⟨U⟩),
      (∀ i, p.leg i = (pointwiseCocone.leg i).app ⟨U⟩) ∧
      (∀ (i j : I) (a : i ⟶ j),
        HEq (p.compare a).hom ((pointwiseCocone.compare a).hom.as.app ⟨U⟩)) ∧
      p.IsBicolimit
  stackification : Stackification J pointwise isGroupoid
  cocone : BicategoricalCocone D stackification.stack
  stackification_compare {i j : I} (a : i ⟶ j) :
    HEq (cocone.compare a).hom.hom
      ((α_ ((D.comp (stackUnderlying J)).map ⟨a⟩) (pointwiseCocone.leg j)
          stackification.η).inv ≫
        (pointwiseCocone.compare a).hom ▷ stackification.η)
  isBicolimit : IsFilteredStackBicolimit J D stackification pointwiseCocone.leg cocone

end HodgeAtoms
