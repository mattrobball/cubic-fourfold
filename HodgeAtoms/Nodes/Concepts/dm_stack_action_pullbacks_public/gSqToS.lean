module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqFst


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








/-- For any scheme `G` over `S`, the first projection of `G ×_S G` followed by `G ⟶ h_S`. -/
noncomputable abbrev gSqToS : StackInGroupoids.Hom (gSq (S := S) (G := G)) (schemeStack S) :=
  Pseudofunctor.StrongTrans.vcomp (gSqFst (S := S) (G := G)) (groupToBase (G := G))

























end HodgeAtoms
