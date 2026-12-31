module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import all HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
import all HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- The route equation of a marked overlap at a point: its action cell compares
the two faces of the kernel pair as the atlas square does. -/
theorem overlapRoute_of_routeEquality {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z Q : StackInGroupoids.{0}} (cover : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (atlas : StackInGroupoids.Hom X.X Q) (toQ : StackInGroupoids.Hom Z Q)
    (sq : (cover ≫ toQ : St P ⟶ St Q) ≅ p ≫ atlas) :
    let R := twoFibreProductStack cover cover
    let first := TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover cover
    let second := TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover
    let proj := groupSchemeActionProjectionPseudofunctor G X
    ∀ (τ : StackInGroupoids.Hom R (groupSchemeActionProduct G X).X)
      (ht : τ.vcomp proj = first.vcomp p)
      (after : (second ≫ p : St R ⟶ St X.X) ≅ τ ≫ act.smul)
      (cell : (act.smul ≫ atlas : St (groupSchemeActionProduct G X).X ⟶ St Q) ≅ proj ≫ atlas),
    let routeA := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) after atlas ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) τ act.smul atlas ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) τ cell ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) τ proj atlas).symm ≪≫
      eqToIso (congrArg (fun h => h.vcomp atlas) ht)
    let routeB := Bicategory.associator (B := SchPseudofunctor.{0}) second p atlas ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) second sq.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) second cover toQ).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm cover cover).symm toQ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) first cover toQ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) first sq ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) first p atlas).symm
    routeA.hom = routeB.hom →
    let O : DmTorsorActionOverlap cover p act := ⟨τ, eqToIso ht.symm, after⟩
    ∀ V y, (atlas.app V).toFunctor.map (cellAt O.afterAction.hom V y) ≫
        cellAt cell.hom V ((O.transition.app V).toFunctor.obj y) ≫
        (atlas.app V).toFunctor.map (cellAt O.before.inv V y) =
      cellAt sq.inv V ((second.app V).toFunctor.obj y) ≫
        (toQ.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} cover cover).inv V y) ≫
        cellAt sq.hom V ((first.app V).toFunctor.obj y) := by
  intro R first second proj τ ht after cell routeA routeB h O
  exact atlasRouteComponent cover p toQ atlas first second (twoFibreProductComm cover cover)
    τ act.smul proj ht sq after cell h

/-- The marked overlap of a stable pair has the group coordinate of the Čech
transition. -/
theorem markedActionOverlap_fst {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) (X : StackOver (Spec (CommRingCat.of k)))
    (act p e after) :
    (a.markedActionOverlap q X act p e after).transition.vcomp (actFst X.toBase) =
      a.cechGroupTransition q :=
  (a.cechActionTransition q X p e).property.1

/-- For the marked overlap of a stable pair, the route equation at a point
compares its action cell with the atlas square. -/
theorem markedActionOverlap_route {k : Type} [Field k] {r : ℕ} {v : ℤ}
    (X : AffineEquivariantDMStack k r)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let u : StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    let cover := (a.principalProjection q).left
    let atlas := (stackActionQuotientAtlasMap T X.stack X.action).left
    let toQ := (a.toQuotient q).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (p : StackInGroupoids.Hom (a.principalCover q).X M.X)
      (e : (p ≫ M.toBase : St (a.principalCover q).X ⟶ St (schemeStack S)) ≅
        u ≫ schemeStackMap a.pair.torsorObject.E.hom)
      (sq : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.principalCover q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp toQ) (p.vcomp atlas))
      (after : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
        ((a.cechActionTransition q M p e).val.vcomp act.smul))
      (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp atlas) ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp atlas)),
      a.atlasRouteEquality X act p e sq after cell →
      let O := a.markedActionOverlap q M act p e after
      ∀ V y, (atlas.app V).toFunctor.map (cellAt O.afterAction.hom V y) ≫
          cellAt cell.hom V ((O.transition.app V).toFunctor.obj y) ≫
          (atlas.app V).toFunctor.map (cellAt O.before.inv V y) =
        cellAt sq.inv V (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).app V).toFunctor.obj y) ≫
          (toQ.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1} cover cover).inv V y) ≫
          cellAt sq.hom V
            (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover cover).app V).toFunctor.obj y) := by
  intro S T M q u cover atlas toQ act p e sq after cell h O
  let τ := a.cechActionTransition q M p e
  exact overlapRoute_of_routeEquality cover p act atlas toQ sq τ.val τ.property.2 after cell h

end HodgeAtoms
