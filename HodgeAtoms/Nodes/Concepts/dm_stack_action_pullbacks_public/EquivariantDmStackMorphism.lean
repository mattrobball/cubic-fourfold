module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction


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











variable [GrpObj G]


/-- Equivariance of `f : X ⟶ Y` against two given `G`-actions: `f` lies over `S`,
together with `id_G × f` and the commuting action square. -/
structure EquivariantDmStackMorphism
    (X Y : StackInGroupoids.{u})
    (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    (toBaseY : StackInGroupoids.Hom Y (schemeStack S))
    (f : StackInGroupoids.Hom X Y)
    (actionX : DmStackGroupAction (S := S) (G := G) X toBaseX)
    (actionY : DmStackGroupAction (S := S) (G := G) Y toBaseY) where
  /-- `f` lies over `S`. -/
  overBase :
    Pseudofunctor.StrongTrans.vcomp f toBaseY = toBaseX
  /-- The morphism `id_G × f : G ×_S X ⟶ G ×_S Y`. -/
  onProduct : StackInGroupoids.Hom (Stack.groupSchemeActionProduct G ⟨X, toBaseX⟩).X (Stack.groupSchemeActionProduct G ⟨Y, toBaseY⟩).X
  /-- `id_G × f` is the identity on `G`. -/
  onProduct_fst :
    Pseudofunctor.StrongTrans.vcomp onProduct (actFst (G := G) toBaseY) =
      actFst (G := G) toBaseX
  /-- `id_G × f` is `f` on `X`. -/
  onProduct_snd :
    Pseudofunctor.StrongTrans.vcomp onProduct (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨Y, toBaseY⟩) =
      Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBaseX⟩) f
  /-- The action square: `smul_X ≫ f = (id_G × f) ≫ smul_Y`. -/
  smul_hom :
    Pseudofunctor.StrongTrans.vcomp actionX.smul f =
      Pseudofunctor.StrongTrans.vcomp onProduct actionY.smul




















end HodgeAtoms
