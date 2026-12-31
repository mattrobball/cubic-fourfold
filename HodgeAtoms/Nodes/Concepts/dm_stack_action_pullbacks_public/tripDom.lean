module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqToS


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S}









/-- `(G ×_S G) ×_S X`. -/
noncomputable abbrev tripDom {X : StackInGroupoids.{u}}
    (toBase : StackInGroupoids.Hom X (schemeStack S)) :=
  twoFibreProductStack (gSqToS (S := S) (G := G)) toBase
























end HodgeAtoms
