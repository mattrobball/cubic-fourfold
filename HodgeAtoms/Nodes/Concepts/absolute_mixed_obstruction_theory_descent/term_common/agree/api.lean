module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- Unfolding of `TransitionsAgree`: the agreement data and its four cell equations,
with the overlap stacks and projections written out. -/
theorem TransitionsAgree_iff {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {act : DmStackGroupAction (G := G) X.X X.toBase}
    {Z Z₁ Z₂ P₁ P₂ W : StackInGroupoids.{0}}
    {g₁ : St Z ⟶ St Z₁} {g₂ : St Z ⟶ St Z₂}
    {q₁ : StackInGroupoids.Hom P₁ Z₁} {q₂ : StackInGroupoids.Hom P₂ Z₂}
    {p₁ : StackInGroupoids.Hom P₁ X.X} {p₂ : StackInGroupoids.Hom P₂ X.X}
    {π : StackInGroupoids.Hom W Z} {u₁ : St W ⟶ St P₁} {u₂ : St W ⟶ St P₂}
    (σ₁ : (π ≫ g₁ : St W ⟶ St Z₁) ≅ u₁ ≫ q₁) (σ₂ : (π ≫ g₂ : St W ⟶ St Z₂) ≅ u₂ ≫ q₂)
    (κ : (u₂ ≫ p₂ : St W ⟶ St X.X) ≅ u₁ ≫ p₁)
    (O₁ : DmTorsorActionOverlap q₁ p₁ act) (O₂ : DmTorsorActionOverlap q₂ p₂ act) :
    TransitionsAgree σ₁ σ₂ κ O₁ O₂ ↔
  ∃ (l₁ : St (twoFibreProductStack π π) ⟶
        St (twoFibreProductStack q₁ q₁))
    (l₂ : St (twoFibreProductStack π π) ⟶ St (twoFibreProductStack q₂ q₂))
    (a₁ : l₁ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₁ q₁ ≅
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π ≫ u₁)
    (b₁ : l₁ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₁ q₁ ≅
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π ≫ u₁)
    (a₂ : l₂ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} q₂ q₂ ≅
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π ≫ u₂)
    (b₂ : l₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} q₂ q₂ ≅
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π ≫ u₂)
    (θ : (l₂ ≫ O₂.transition : St (twoFibreProductStack π π) ⟶
        St (groupSchemeActionProduct G X).X) ≅ l₁ ≫ O₁.transition),
    (∀ V y, (q₁.app V).toFunctor.map (cellAt a₁.hom V y) ≫
        cellAt σ₁.inv V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
        (g₁.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
        cellAt σ₁.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) =
      cellAt (twoFibreProductComm.{0, 1} q₁ q₁).hom V ((l₁.app V).toFunctor.obj y) ≫
        (q₁.app V).toFunctor.map (cellAt b₁.hom V y)) ∧
    (∀ V y, (q₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫
        cellAt σ₂.inv V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
        (g₂.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} π π).hom V y) ≫
        cellAt σ₂.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) =
      cellAt (twoFibreProductComm.{0, 1} q₂ q₂).hom V ((l₂.app V).toFunctor.obj y) ≫
        (q₂.app V).toFunctor.map (cellAt b₂.hom V y)) ∧
    (∀ V y, cellAt O₂.before.hom V ((l₂.app V).toFunctor.obj y) ≫
        ((groupSchemeActionProjectionPseudofunctor G X).app V).toFunctor.map (cellAt θ.hom V y) =
      (p₂.app V).toFunctor.map (cellAt a₂.hom V y) ≫
        cellAt κ.hom V (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} π π).app V).toFunctor.obj y) ≫
        (p₁.app V).toFunctor.map (cellAt a₁.inv V y) ≫
        cellAt O₁.before.hom V ((l₁.app V).toFunctor.obj y)) ∧
    (∀ V y, cellAt O₂.afterAction.hom V ((l₂.app V).toFunctor.obj y) ≫
        (act.smul.app V).toFunctor.map (cellAt θ.hom V y) =
      (p₂.app V).toFunctor.map (cellAt b₂.hom V y) ≫
        cellAt κ.hom V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} π π).app V).toFunctor.obj y) ≫
        (p₁.app V).toFunctor.map (cellAt b₁.inv V y) ≫
        cellAt O₁.afterAction.hom V ((l₁.app V).toFunctor.obj y)) :=
  Iff.rfl

end HodgeAtoms
