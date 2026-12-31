module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}

/-- Postcomposition of a map from a represented action with an equivariant map of
coherent actions, including its effect on vertical modifications. -/
@[blueprint "stack_action_quotient_postcomp"]
def coherentEquivariantMapsPostcomp (α : A.action ⟶ B.action) (Q : Mod (Over S) G.X) :
    CoherentEquivariantMaps G A Q ⥤ CoherentEquivariantMaps G B Q := by
  let D := SchemeActionLabels G Q
  let P := Pseudofunctor.Grothendieck.forget A.action
  let P' := Pseudofunctor.Grothendieck.forget B.action
  let post := (Functor.whiskeringRight D _ _).obj (Pseudofunctor.Grothendieck.map α)
  let forget := (Functor.whiskeringRight D _ _).obj P
  let forget' := (Functor.whiskeringRight D _ _).obj P'
  let incl : CoherentEquivariantMaps G A Q ⥤ _ := Functor.Fiber.fiberInclusion
  refine Functor.Fiber.inducedFunctor (F := incl ⋙ post) ?_
  change (incl ⋙ post) ⋙ forget' = _
  have h : post ⋙ forget' = forget := rfl
  exact (Functor.assoc _ _ _).trans
    ((congrArg (incl ⋙ ·) h).trans Functor.Fiber.fiberInclusion_comp_eq_const)




end HodgeAtoms.Stack
