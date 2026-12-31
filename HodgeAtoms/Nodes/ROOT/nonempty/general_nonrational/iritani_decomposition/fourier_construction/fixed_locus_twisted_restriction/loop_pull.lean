module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled
public section
set_option autoImplicit false
open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
variable {Q D C L : StackInGroupoids.{0}} {q : StackInGroupoids.Hom Q D}

/-- A loop of the base map induces a Cartesian action on the pulled
curve. Its second projection implements the specified loop. -/
theorem bigJFixed_loop_pull (π : StackInGroupoids.Hom C D) (e : Cell(Q,D; I(Q).vcomp q,q)) :
    let k := pulledCurveBaseMap π I(Q) e
    let a := pulledCurveBaseMap_over π I(Q) e
    ∃ (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack q π).toSchPseudofunctor)
        fst(q,π) I(Q) k fst(q,π))
      (b : Cell(twoFibreProductStack q π,C; k.vcomp snd(q,π),snd(q,π))),
    cartesianSquareCell sq = a ∧
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) fst(q,π) I(Q) q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) fst(q,π) e ≪≫
        twoFibreProductComm q π =
      Bicategory.associator (B := SchPseudofunctor.{0}) k fst(q,π) q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k (twoFibreProductComm q π) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) k snd(q,π) π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b π := by
  intro k a
  obtain ⟨sq,hs⟩ := pulledCurveBaseMap_cartesian π I(Q) e
  refine ⟨sq,twoFibreProductLift_sndIso q π _ _ _,hs,?_⟩
  apply Iso.ext
  have h := twoFibreProductLift_comm q π (fst(q,π) ≫ I(Q)) snd(q,π)
    (Bicategory.associator (B := SchPseudofunctor.{0}) fst(q,π) I(Q) q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) fst(q,π) e ≪≫
      twoFibreProductComm q π)
  exact h

end HodgeAtoms.Stack
