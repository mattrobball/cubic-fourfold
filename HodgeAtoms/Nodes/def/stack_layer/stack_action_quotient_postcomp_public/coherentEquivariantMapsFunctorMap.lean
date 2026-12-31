module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsFunctor

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}


/-- Postcomposition is natural with respect to restriction of the source scheme with action. -/
def coherentEquivariantMapsFunctorMap (α : A.action ⟶ B.action) :
    coherentEquivariantMapsFunctor G A ⟶ coherentEquivariantMapsFunctor G B where
  app Q := (coherentEquivariantMapsPostcomp G α Q.unop).toCatHom
  naturality {_ _} a := by
    apply Cat.Hom.ext
    apply eq_of_comp_fiberInclusion
    rfl



end HodgeAtoms.Stack
