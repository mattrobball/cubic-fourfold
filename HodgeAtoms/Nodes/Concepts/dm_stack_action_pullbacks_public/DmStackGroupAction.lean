module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSqSnd
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.overStackMap
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripFst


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

local notation "gBase" => groupToBase (G := G)
/-- A left action of the group scheme `G` over `S` on a stack `X`.
The acted-on stack does not lie in `Over S`, so this is not a `ModObj` structure.
It stores the action morphism `smul : G ×_S X ⟶ X` together with the unit and
multiplication laws, in the shape of `ModObj.one_smul` and `ModObj.mul_smul`.
Multiplication of `G` is `MonObj.mul`, and the unit is `MonObj.one`. -/
structure DmStackGroupAction (X : StackInGroupoids.{u})
    (toBase : StackInGroupoids.Hom X (schemeStack S)) where
  /-- Action morphism `G ×_S X ⟶ X`. -/
  smul : StackInGroupoids.Hom (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X X
  /-- The action lies over `S`. -/
  smul_over :
    Pseudofunctor.StrongTrans.vcomp smul toBase =
      (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase
  /-- The unit section of the action, `X ⟶ G ×_S X`. -/
  unitMap : StackInGroupoids.Hom X (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X
  /-- On the `G` factor the unit section is the unit of `G`. -/
  unitMap_fst :
    Pseudofunctor.StrongTrans.vcomp unitMap (actFst (G := G) toBase) =
      Pseudofunctor.StrongTrans.vcomp toBase
        (schemeStackMap ((Over.forget S).map (η[G])))
  /-- On the `X` factor the unit section is the identity. -/
  unitMap_snd :
    Pseudofunctor.StrongTrans.vcomp unitMap (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  /-- Unit law: the unit section followed by the action is the identity. -/
  one_smul :
    Pseudofunctor.StrongTrans.vcomp unitMap smul =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  /-- Comparison of the monoidal square `G ⊗ G` with the stack fibre product `G ×_S G`. -/
  schemeProdCompare :
    StackInGroupoids.Hom (overStack (G ⊗ G)) (gSq (G := G))
  /-- The comparison commutes with the first projection. -/
  schemeProdCompare_fst :
    Pseudofunctor.StrongTrans.vcomp schemeProdCompare (gSqFst (G := G)) =
      overStackMap (fst G G)
  /-- The comparison commutes with the second projection. -/
  schemeProdCompare_snd :
    Pseudofunctor.StrongTrans.vcomp schemeProdCompare (gSqSnd (G := G)) =
      overStackMap (snd G G)
  /-- Multiplication of `G`, as a morphism `G ×_S G ⟶ h_G`. -/
  mulStack : StackInGroupoids.Hom (gSq (G := G)) (schemeStack G.left)
  /-- `mulStack` is `MonObj.mul` under `schemeProdCompare`. -/
  mulStack_eq_monoidal :
    Pseudofunctor.StrongTrans.vcomp schemeProdCompare mulStack =
      overStackMap (μ[G])
  /-- Multiplication lies over `S`. -/
  mulStack_over :
    Pseudofunctor.StrongTrans.vcomp mulStack gBase =
      Pseudofunctor.StrongTrans.vcomp (gSqFst (G := G)) gBase
  /-- `(μ ▷ X) : (G ×_S G) ×_S X ⟶ G ×_S X`. -/
  mulWhisker : StackInGroupoids.Hom (tripDom (G := G) toBase) (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X
  /-- `mulWhisker` is multiplication on the group factor. -/
  mulWhisker_fst :
    Pseudofunctor.StrongTrans.vcomp mulWhisker (actFst (G := G) toBase) =
      Pseudofunctor.StrongTrans.vcomp (tripFst (G := G) toBase) mulStack
  /-- `mulWhisker` is the identity on `X`. -/
  mulWhisker_snd :
    Pseudofunctor.StrongTrans.vcomp mulWhisker (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G)) toBase
  /-- `(G ◁ smul) : G ×_S (G ×_S X) ⟶ G ×_S X`. -/
  actWhisker :
    StackInGroupoids.Hom
      (twoFibreProductStack gBase (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase)
      (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X
  /-- `actWhisker` is the identity on the outer `G`. -/
  actWhisker_fst :
    Pseudofunctor.StrongTrans.vcomp actWhisker (actFst (G := G) toBase) =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gBase (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase
  /-- `actWhisker` is the action on the inner factor. -/
  actWhisker_snd :
    Pseudofunctor.StrongTrans.vcomp actWhisker (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gBase (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase) smul
  /-- Rebracketing `(G ×_S G) ×_S X ⟶ G ×_S (G ×_S X)`. -/
  assoc : StackInGroupoids.Hom (tripDom (G := G) toBase)
    (twoFibreProductStack gBase (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase)
  /-- First group factor of the rebracketing. -/
  assoc_fst :
    Pseudofunctor.StrongTrans.vcomp assoc
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} gBase (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase) =
      Pseudofunctor.StrongTrans.vcomp (tripFst (G := G) toBase) (gSqFst (G := G))
  /-- Second group factor of the rebracketing. -/
  assoc_snd_fst :
    Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp assoc
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gBase (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase))
        (actFst (G := G) toBase) =
      Pseudofunctor.StrongTrans.vcomp (tripFst (G := G) toBase) (gSqSnd (G := G))
  /-- The `X` factor of the rebracketing. -/
  assoc_snd_snd :
    Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp assoc
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} gBase (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase))
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G)) toBase
  /-- Multiplication law: acting after multiplying `G` equals acting twice. -/
  mul_smul :
    Pseudofunctor.StrongTrans.vcomp mulWhisker smul =
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp assoc actWhisker) smul
  /-- Face of the action groupoid that forgets the outer group element, `(g, h, x) ↦ (h, x)`. -/
  faceDrop : StackInGroupoids.Hom (tripDom (G := G) toBase) (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X
  /-- `faceDrop` keeps the inner group element. -/
  faceDrop_fst :
    Pseudofunctor.StrongTrans.vcomp faceDrop (actFst (G := G) toBase) =
      Pseudofunctor.StrongTrans.vcomp (tripFst (G := G) toBase) (gSqSnd (G := G))
  /-- `faceDrop` is the identity on `X`. -/
  faceDrop_snd :
    Pseudofunctor.StrongTrans.vcomp faceDrop (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G)) toBase





















end HodgeAtoms
