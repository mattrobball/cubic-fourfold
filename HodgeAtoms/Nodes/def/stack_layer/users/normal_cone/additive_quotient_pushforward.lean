module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.joint_monoidal_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The underlying transformation and fibre structures of the chosen pushforward. -/
def IsAdditiveQuotientPushforward {d e : Arrow (Sheaf J AddCommGrpCat.{w})}
    (sq : d ⟶ e) (f : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)) : Prop :=
  let push := (@Classical.choose _ _ (QuotientObject.exists_joint_monoidal_assignment (J := J)))
    d.hom e.hom
  f.toStrongTrans = push.trans sq.left sq.right sq.w.symm ∧
    ∀ U, HEq (f.braided U) (push.fiber sq.left sq.right sq.w.symm U.as.unop)


end HodgeAtoms.Stack
