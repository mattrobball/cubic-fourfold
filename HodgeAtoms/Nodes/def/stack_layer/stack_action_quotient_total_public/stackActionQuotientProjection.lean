module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))









section Torsors

local notation "TorsorSlice" => quotientSlice G.X (Over.mk (𝟙 S))

open Pseudofunctor.CoGrothendieck QuotientStack




/-- The projection sending an equivariant map from a torsor to the base of the torsor. -/
def stackActionQuotientProjection {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    StackActionQuotientTotal G A ⥤ Over S :=
  Pseudofunctor.CoGrothendieck.forget _ ⋙ Pseudofunctor.CoGrothendieck.forget (TorsorSlice)

end Torsors

end HodgeAtoms.Stack
