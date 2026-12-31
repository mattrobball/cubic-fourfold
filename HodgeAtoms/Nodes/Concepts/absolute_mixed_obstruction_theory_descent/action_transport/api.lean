module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
import all HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.transport

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false


set_option cleanup.letToHave false

/-- A change of trivializations by the action label on the classifying
stack suffices to construct the specified equivariance of the atlas lift. -/
theorem goodPairAfterAction_of_translation {k : Type u} [Field k] {r : ℕ} {v : ℤ}
    (X : AffineEquivariantDMStack k r)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let atlas := (stackActionQuotientAtlasMap T X.stack X.action).left
    let toQ := (a.toQuotient q).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
    (p : StackInGroupoids.Hom P.X M.X)
    (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
    (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.X.toSchPseudofunctor)
        (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
      (cover.vcomp toQ) (p.vcomp atlas))
    (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
        (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
      (act.smul.vcomp atlas)
      ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp atlas)),
    let K := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor
    let D := (quotientStackOver T.X (Over.mk (𝟙 S))).X
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      (cell : (atlas ≫ q.left : M.X.toSchPseudofunctor ⟶ D.toSchPseudofunctor) ≅ M.toBase ≫ n),
      IsTwoCartesianWithCell q.left n atlas M.toBase cell →
      let τ := a.cechActionTransition q M p e
      let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cover cover
      let second := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} cover cover
      let proj := groupSchemeActionProjectionPseudofunctor T.X M
      let tailIso :=
        Bicategory.associator (B := SchPseudofunctor.{u}) τ.val act.smul atlas ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) τ.val actAtlasCell ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) τ.val proj atlas).symm ≪≫
        eqToIso (congrArg (fun h => h.vcomp atlas) τ.property.2)
      let w : K ⟶ M.X.toSchPseudofunctor := τ.val.vcomp act.smul
      ∀ (R : (a.mixed q).X.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (α : (toQ ≫ q.left : (a.mixed q).X.toSchPseudofunctor ⟶ D.toSchPseudofunctor) ≅ R),
      IsAtlasTranslationComparison (P := P.X) (Z := (a.mixed q).X)
        (X := M.X) (Q := (stackActionQuotient T X.stack X.action).X)
        (S := schemeStack S) (D := D) (K := K)
        (v := cover) (p := p) (f := toQ) (i := atlas) (q := q.left)
        (l := M.toBase) (n := n) (R := R)
        sqAtlas cell α first second (twoFibreProductComm.{u, u + 1} cover cover) w tailIso →
      ∃ afterAction, a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell := by
  intro S T M q P U z u t cover atlas toQ act p e sqAtlas actAtlasCell K D n cell h
  intro τ first second proj tailIso w R α hκ
  exact IsAtlasTranslationComparison.lift (P := P.X) (Z := (a.mixed q).X)
    (X := M.X) (Q := (stackActionQuotient T X.stack X.action).X)
    (S := schemeStack S) (D := D) (K := K)
    (v := cover) (p := p) (f := toQ) (i := atlas) (q := q.left)
    (l := M.toBase) (n := n) (R := R)
    sqAtlas cell α first second (twoFibreProductComm.{u, u + 1} cover cover) w tailIso h hκ

end HodgeAtoms.Stack
