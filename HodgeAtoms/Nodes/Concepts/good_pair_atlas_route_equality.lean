module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The change-of-lift cell on the second face and the atlas pullback cell give
the same identification of the two faces over the quotient: pasting afterAction
and the invariance of the atlas class under the action agrees with pasting the
atlas pullback cell on both kernel-pair faces. -/
@[blueprint "good_pair_atlas_route_equality"]
def EdidinGrahamStablePair.atlasRouteEquality {k : Type u} [Field k] {r : ℕ} {v : ℤ}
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
    (act : DmStackGroupAction (G := T.X) M.X M.toBase) →
    (p : StackInGroupoids.Hom P.X M.X) →
    (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t) →
    (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.X.toSchPseudofunctor)
        (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
      (cover.vcomp toQ) (p.vcomp atlas)) →
    (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} cover cover).vcomp p)
      ((a.cechActionTransition q M p e).val.vcomp act.smul)) →
    (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
        (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
      (act.smul.vcomp atlas)
      ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp atlas)) →
    Prop := by
  intro S T M q P U z u t cover atlas toQ act p e sqAtlas afterAction actAtlasCell
  let τ := a.cechActionTransition q M p e
  let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cover cover
  let second := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} cover cover
  let proj := groupSchemeActionProjectionPseudofunctor T.X M
  let routeA := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) afterAction atlas ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) τ.val act.smul atlas ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) τ.val actAtlasCell ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) τ.val proj atlas).symm ≪≫
    eqToIso (congrArg (fun h => h.vcomp atlas) τ.property.2)
  let routeB := Bicategory.associator (B := SchPseudofunctor.{u}) second p atlas ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) second sqAtlas.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) second cover toQ).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductComm cover cover).symm toQ ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) first cover toQ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) first sqAtlas ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) first p atlas).symm
  exact routeA.hom = routeB.hom

end HodgeAtoms.Stack
