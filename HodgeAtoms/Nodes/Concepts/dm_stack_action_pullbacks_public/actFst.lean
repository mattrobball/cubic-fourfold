module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.groupToBase
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct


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




/-- The first projection of the 2-fibre product of the stack of `G` with `X` over the
stack of `S`. Its source is the underlying stack of the action product of `G` and `X`
over `S`, and its target is the stack of `G`. It is the morphism induced by the `G` factor. -/
abbrev actFst {X : StackInGroupoids.{u}}
    (toBase : StackInGroupoids.Hom X (schemeStack S)) :
    StackInGroupoids.Hom
      (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X (schemeStack G.left) :=
  TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (groupToBase (G := G)) toBase





























end HodgeAtoms
