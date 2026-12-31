module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripDom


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










noncomputable abbrev tripFst {X : StackInGroupoids.{u}}
    (toBase : StackInGroupoids.Hom X (schemeStack S)) :
    StackInGroupoids.Hom (tripDom (G := G) toBase) (gSq (S := S) (G := G)) :=
  TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (gSqToS (S := S) (G := G)) toBase























end HodgeAtoms
