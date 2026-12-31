module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair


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



variable (S G) {X : StackInGroupoids.{u}}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}

/-- Vertical composition of morphisms of stacks in groupoids is associative. -/
private lemma vcomp_assoc_stack {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
    (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D) :
    Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp a b) c =
      Pseudofunctor.StrongTrans.vcomp a (Pseudofunctor.StrongTrans.vcomp b c) := by
  apply cat_strongTrans_ext
  · intro V
    rfl
  · intro V W v x
    apply heq_of_eq
    erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    simp
    rfl

/-- `b ≫ pr = r ≫ act` on `(G ×_S G) ×_S X`, the middle face of the cocycle. -/
theorem equivariantLinearization_hbq
    (action : DmStackGroupAction (S := S) (G := G) X toBase) :
    Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) =
      Pseudofunctor.StrongTrans.vcomp action.faceDrop action.smul := by
  have hface : Pseudofunctor.StrongTrans.vcomp action.assoc
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (groupToBase (G := G))
        (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).toBase) = action.faceDrop :=
    equivariantLinearization_hbq_action_product_hom_ext
      (action.assoc_snd_fst.trans action.faceDrop_fst.symm)
      (action.assoc_snd_snd.trans action.faceDrop_snd.symm)
  rw [vcomp_assoc_stack, action.actWhisker_snd, ← vcomp_assoc_stack, hface]


















end HodgeAtoms
