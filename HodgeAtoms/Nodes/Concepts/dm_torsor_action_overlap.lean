module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)

/-- Comparison from the actual Čech overlap to the action groupoid. -/
@[blueprint "dm_torsor_action_overlap"]
structure DmTorsorActionOverlap where
  transition : StackInGroupoids.Hom (twoFibreProductStack q q) (groupSchemeActionProduct G X).X
  before : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (twoFibreProductStack q q).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q).vcomp p)
    (transition.vcomp (groupSchemeActionProjectionPseudofunctor G X))
  afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (twoFibreProductStack q q).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q).vcomp p) (transition.vcomp action.smul)

end HodgeAtoms
