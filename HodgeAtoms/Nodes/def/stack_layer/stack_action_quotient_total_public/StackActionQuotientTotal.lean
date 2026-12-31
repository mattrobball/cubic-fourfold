module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))









section Torsors


open Pseudofunctor.CoGrothendieck QuotientStack



/-- The total category of torsors with equivariant maps to the action. It is the
Grothendieck construction of the equivariant map categories on total spaces of torsors. -/
@[blueprint "stack_action_quotient_total"]
abbrev StackActionQuotientTotal {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :=
  (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
    (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor').CoGrothendieck


end Torsors

end HodgeAtoms.Stack
