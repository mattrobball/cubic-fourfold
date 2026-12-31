module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {B : CoherentGroupPresheafAction (yonedaGrp.obj G) H}



/-- Equivariant postcomposition on the total category of the quotient. -/
def stackActionQuotientTotalMap (α : A.action ⟶ B.action) :
    StackActionQuotientTotal G A ⥤ StackActionQuotientTotal G B :=
  Pseudofunctor.CoGrothendieck.map ((𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'.mapNatTrans
    (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G α)))


end HodgeAtoms.Stack
