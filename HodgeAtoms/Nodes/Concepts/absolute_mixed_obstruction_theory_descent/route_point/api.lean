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

public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
import all HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
import all HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.edge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triple_from_atlas.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.faithful_atlas
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.pair_coordinates

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluating the two pasted atlas routes gives equality of arrows
with the prescribed source change on the action side. -/
theorem atlasRouteComponent {P Z Q H M R : SchPseudofunctor.{u}}
    (cover : P ⟶ Z) (p : P ⟶ M) (toQ : Z ⟶ Q) (atlas : M ⟶ Q)
    (f b : R ⟶ P) (δ : f ≫ cover ≅ b ≫ cover)
    (τ : R ⟶ H) (m pr : H ⟶ M) (ht : τ ≫ pr = f ≫ p)
    (sqAtlas : cover ≫ toQ ≅ p ≫ atlas)
    (afterAction : b ≫ p ≅ τ ≫ m) (actAtlasCell : m ≫ atlas ≅ pr ≫ atlas) :
  let routeA := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) afterAction atlas ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) τ m atlas ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) τ actAtlasCell ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) τ pr atlas).symm ≪≫
    eqToIso (congrArg (· ≫ atlas) ht)
  let routeB := Bicategory.associator (B := SchPseudofunctor.{u}) b p atlas ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b sqAtlas.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) b cover toQ).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ.symm toQ ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) f cover toQ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f sqAtlas ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) f p atlas).symm
  routeA.hom = routeB.hom →
    ∀ V y,
      let F := (atlas.app V).toFunctor
      F.map (cellAt afterAction.hom V y) ≫
        cellAt actAtlasCell.hom V ((τ.app V).toFunctor.obj y) ≫
        F.map (cellAt (eqToIso ht.symm).inv V y) =
      cellAt sqAtlas.inv V ((b.app V).toFunctor.obj y) ≫
        (toQ.app V).toFunctor.map (cellAt δ.inv V y) ≫
        cellAt sqAtlas.hom V ((f.app V).toFunctor.obj y) := by
  intro routeA routeB h V y F
  let d : (τ ≫ pr) ≫ atlas ≅ (f ≫ p) ≫ atlas := eqToIso (congrArg (· ≫ atlas) ht)
  have hd : cellAt d.hom V y = F.map (cellAt (eqToIso ht.symm).inv V y) := by
    unfold d
    erw [← whiskerRightIso_eqToIso ht atlas]
    rfl
  have he : F.map (cellAt afterAction.hom V y) ≫ 𝟙 _ ≫
      cellAt actAtlasCell.hom V ((τ.app V).toFunctor.obj y) ≫ 𝟙 _ ≫ cellAt d.hom V y =
      𝟙 _ ≫ cellAt sqAtlas.inv V ((b.app V).toFunctor.obj y) ≫ 𝟙 _ ≫
        (toQ.app V).toFunctor.map (cellAt δ.inv V y) ≫ 𝟙 _ ≫
        cellAt sqAtlas.hom V ((f.app V).toFunctor.obj y) ≫ 𝟙 _ :=
    congrArg (fun r => cellAt r V y) h
  simp only [Category.id_comp, Category.comp_id, hd] at he
  exact he

/-- The action comparison over a quotient sends two successive actions
to the composite of their identifications with the starting point. -/
def ActionAtlasMultiplicative {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    {Q : StackInGroupoids.{u}} (A : StackInGroupoids.Hom X.X Q)
    (c : (act.smul ≫ A : (groupSchemeActionProduct G X).X.toSchPseudofunctor ⟶
        Q.toSchPseudofunctor) ≅ groupSchemeActionProjectionPseudofunctor G X ≫ A) : Prop :=
  let r := act.faceDrop
  let m := act.mulWhisker
  let t := act.assoc.vcomp act.actWhisker
  let hmq := act.mulWhisker_snd.trans act.faceDrop_snd.symm
  let hbq := equivariantLinearization_hbq S G act
  (∀ V (y : (tripDom (G := G) X.toBase).toSchPseudofunctor.obj V),
      let F := (A.app V).toFunctor
      let α := fun f : StackInGroupoids.Hom (tripDom (G := G) X.toBase)
          (groupSchemeActionProduct G X).X => cellAt c.hom V ((f.app V).toFunctor.obj y)
      let d := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (tripDom (G := G) X.toBase).toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ hmq
      let e := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (tripDom (G := G) X.toBase).toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ hbq
      let g := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (tripDom (G := G) X.toBase).toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ act.mul_smul
      inv (F.map (cellAt g.hom V y)) ≫ α m =
        α t ≫ F.map (cellAt e.hom V y) ≫ α r ≫ inv (F.map (cellAt d.hom V y)))

/-- For a transition with prescribed source coordinate, the two atlas
routes and multiplicativity supply a compatible action triple whenever
the three group coordinates have the indicated common lift. -/
theorem tripleOfMarkedTransition {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z Q : StackInGroupoids.{u}} (cover : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (atlas : StackInGroupoids.Hom X.X Q) (toQ : StackInGroupoids.Hom Z Q)
    (sqAtlas : (cover ≫ toQ : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ atlas)
    (hA : ∀ V, (atlas.app V).toFunctor.Faithful) :
  let R := twoFibreProductStack cover cover
  let first := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} cover cover
  let second := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} cover cover
  let proj := groupSchemeActionProjectionPseudofunctor G X
  ∀ (τ : StackInGroupoids.Hom R (groupSchemeActionProduct G X).X)
    (ht : τ.vcomp proj = first.vcomp p)
    (afterAction : (second ≫ p : R.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ τ ≫ act.smul)
    (actAtlasCell : (act.smul ≫ atlas : (groupSchemeActionProduct G X).X.toSchPseudofunctor ⟶
      Q.toSchPseudofunctor) ≅ proj ≫ atlas),
  let routeA := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) afterAction atlas ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) τ act.smul atlas ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) τ actAtlasCell ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) τ proj atlas).symm ≪≫
    eqToIso (congrArg (fun h => h.vcomp atlas) ht)
  let routeB := Bicategory.associator (B := SchPseudofunctor.{u}) second p atlas ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) second sqAtlas.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) second cover toQ).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductComm cover cover).symm toQ ≪≫
    Bicategory.associator (B := SchPseudofunctor.{u}) first cover toQ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) first sqAtlas ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) first p atlas).symm
  routeA.hom = routeB.hom →
  ActionAtlasMultiplicative (X := X) act atlas actAtlasCell →
  let O : DmTorsorActionOverlap cover p act := ⟨τ, eqToIso ht.symm, afterAction⟩
  let a := first
  let b := second
  let r := act.faceDrop
  let m := act.mulWhisker
  let t := act.assoc.vcomp act.actWhisker
  let pr := proj
  (∀ (D : StackInGroupoids.{u}) (i j k : StackInGroupoids.Hom D R),
      i.vcomp a = k.vcomp a → i.vcomp b = j.vcomp a → j.vcomp b = k.vcomp b →
      ∃ τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase),
        (i.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp r).vcomp (actFst X.toBase) ∧
        (j.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp t).vcomp (actFst X.toBase) ∧
        (k.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp m).vcomp (actFst X.toBase) ∧
        ((i.vcomp a).vcomp p) = τ.vcomp (r.vcomp pr)) →
    dmTorsorActionTriple cover p act O := by
  intro R first second proj τ ht afterAction actAtlasCell routeA routeB h mul O a b r m t pr coords
  refine dmTorsorActionTriple_of_atlas cover p act O atlas toQ sqAtlas hA actAtlasCell ?_ mul coords
  exact atlasRouteComponent cover p toQ atlas first second (twoFibreProductComm cover cover)
    τ act.smul proj ht sqAtlas afterAction actAtlasCell h

/-- A multiplicative atlas cell compatible with the marked change of lift
gives the full torsor triple on the good-pair principal cover. -/
theorem goodPairTripleOfAtlas {k : Type} [Field k] {r : ℕ} {v : ℤ}
    (X : AffineEquivariantDMStack k r)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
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
    (afterAction : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor))
      ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover).vcomp p)
      ((a.cechActionTransition q M p e).val.vcomp act.smul))
    (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
        (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
      (act.smul.vcomp atlas)
      ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp atlas)),
    a.atlasRouteEquality X act p e sqAtlas afterAction actAtlasCell →
    ActionAtlasMultiplicative (X := M) act atlas actAtlasCell →
    dmTorsorActionTriple cover p act (a.markedActionOverlap q M act p e afterAction) := by
  intro S T M q P U z u t cover atlas toQ act p e sqAtlas afterAction actAtlasCell h mul
  let τ := a.cechActionTransition q M p e
  refine tripleOfMarkedTransition cover p act atlas toQ sqAtlas
    (stackActionQuotientAtlasMap_faithful T X.stack X.action)
    τ.val τ.property.2 afterAction actAtlasCell h mul ?_
  exact goodPairTripleCoordinates a q M act p (a.markedActionOverlap q M act p e afterAction) τ.property.1

end HodgeAtoms.Stack
