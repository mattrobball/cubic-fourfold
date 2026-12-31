module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.SchemeActionLabels
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionPointsMap

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))




/-- An equivariant map of schemes changes the point component and retains the group label. -/
def schemeActionLabelsMap {Q R : Mod (Over S) G.X} (a : Q ⟶ R) :
    SchemeActionLabels G Q ⥤ SchemeActionLabels G R :=
  Grothendieck.map (Functor.whiskerRight (schemeActionPointsMap G a) discreteCat.{u, u})





section Torsors







end Torsors

end HodgeAtoms.Stack
