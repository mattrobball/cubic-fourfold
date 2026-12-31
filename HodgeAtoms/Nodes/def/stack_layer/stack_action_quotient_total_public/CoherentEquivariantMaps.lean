module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.SchemeActionLabels

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))





/-- Equivariant maps from a represented action to a coherent action, encoded as functors
over the group labels. Morphisms are vertical natural transformations. -/
abbrev CoherentEquivariantMaps {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (Q : Mod (Over S) G.X) :=
  ((Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)).Fiber
    (Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u}))




section Torsors







end Torsors

end HodgeAtoms.Stack
