module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For the marked mixed cover only the evaluation cell on the after-action
face is needed to complete the Čech-to-action overlap. -/
@[blueprint "good_pair_marked_action_overlap"]
def EdidinGrahamStablePair.markedActionOverlap {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) (X : StackOver (Spec (CommRingCat.of k))) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let cover := (a.principalProjection q).left
    let K := StackInGroupoids.twoFiberProduct cover cover
    let second : StackInGroupoids.Hom K (a.principalCover q).X := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} cover cover
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let toU : StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap a.pair.torsorObject.π.left)
    (act : DmStackGroupAction (G := T.X) X.X X.toBase) →
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X) →
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (a.principalCover q).X.toSchPseudofunctor)
      (G := (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor))
      (p.vcomp X.toBase) (toU.vcomp (schemeStackMap a.pair.torsorObject.E.hom))) →
    (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := K.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (second.vcomp p) ((a.cechActionTransition q X p e).val.vcomp act.smul)) →
      DmTorsorActionOverlap cover p act := by
  intro T cover K second z toU act p e afterAction
  let τ := a.cechActionTransition q X p e
  exact { transition := τ.val, before := eqToIso τ.property.2.symm, afterAction := afterAction }

end HodgeAtoms.Stack
