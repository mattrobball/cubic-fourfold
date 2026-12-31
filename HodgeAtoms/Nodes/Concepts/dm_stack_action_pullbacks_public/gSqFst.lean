module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSq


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






abbrev gSqFst : StackInGroupoids.Hom (HodgeAtoms.gSq (S := S) (G := G)) (schemeStack G.left) :=
  TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (groupToBase (G := G)) (groupToBase (G := G))



























end HodgeAtoms
