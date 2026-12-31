module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import all HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.route.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.faithful_atlas
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.cech_diagonal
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

/-- The marked overlap uses the specified comparison with the action. -/
theorem markedActionOverlap_eq {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) (X : StackOver (Spec (CommRingCat.of k)))
    (act p e after) :
    a.markedActionOverlap q X act p e after =
      ⟨(a.cechActionTransition q X p e).val, eqToIso (a.cechActionTransition q X p e).property.2.symm,
        after⟩ := by unfold EdidinGrahamStablePair.markedActionOverlap; exact Eq.refl _

/-- The atlas route and its normalization force the marked action cell to
be the identity up to equality of its endpoints on the diagonal. -/
theorem markedAfterActionDiagonal {k : Type} [Field k] {r : ℕ} {v : ℤ}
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
      (∀ V x, ∃ h, cellAt cell.hom V ((act.unitMap.app V).toFunctor.obj x) = eqToHom h) →
      ∀ V (x : (a.principalCover q).X.toSchPseudofunctor.obj V),
        ∃ h, cellAt after.hom V ⟨x, x, Iso.refl _⟩ = eqToHom h := by
  intro S T M q u cover atlas toQ act p e sq after cell hr hu V x
  let τ := a.cechActionTransition q M p e
  let y : (StackInGroupoids.twoFiberProduct cover cover).toSchPseudofunctor.obj V :=
    ⟨x, x, Iso.refl _⟩
  let F := (atlas.app V).toFunctor
  let m := (p.app V).toFunctor.obj x
  have ht : (τ.val.app V).toFunctor.obj y = (act.unitMap.app V).toFunctor.obj m :=
    congrArg (fun l : (a.principalCover q).X.toSchPseudofunctor ⟶ (groupSchemeActionProduct T.X M).X.toSchPseudofunctor => (Pseudofunctor.StrongTrans.app l V).toFunctor.obj x)
      (cechActionTransition_unit a q M act p e)
  have hm : (act.smul.app V).toFunctor.obj ((τ.val.app V).toFunctor.obj y) = m :=
    (congrArg (act.smul.app V).toFunctor.obj ht).trans
      (congrArg (fun l : M.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor => (Pseudofunctor.StrongTrans.app l V).toFunctor.obj m) act.one_smul)
  have hc : ∃ h, cellAt cell.hom V ((τ.val.app V).toFunctor.obj y) = eqToHom h := by
    rw [ht]
    exact hu V m
  have hb {A B : SchPseudofunctor.{0}} {l r : A ⟶ B} (h : l = r) (x : A.obj V) :
      ∃ d, cellAt (eqToIso h).inv V x = eqToHom d := by
    subst r
    exact ⟨rfl, rfl⟩
  have h := markedActionOverlap_route X a act p e sq after cell hr V y
  rw [markedActionOverlap_eq] at h
  change F.map (cellAt after.hom V y) ≫ cellAt cell.hom V ((τ.val.app V).toFunctor.obj y) ≫
      F.map (cellAt (eqToIso (C := (twoFibreProductStack cover cover).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) τ.property.2.symm).inv V y) =
    cellAt sq.inv V x ≫ (toQ.app V).toFunctor.map (𝟙 _) ≫ cellAt sq.hom V x at h
  obtain ⟨_, ec⟩ := hc
  obtain ⟨_, eb⟩ := hb τ.property.2.symm y
  have hs : cellAt sq.inv V x ≫ cellAt sq.hom V x = 𝟙 _ :=
    congrArg (fun r => cellAt r V x) sq.inv_hom_id
  rw [ec, eb, eqToHom_map, eqToHom_trans, CategoryTheory.Functor.map_id] at h
  have hn := h.trans ((congrArg (cellAt sq.inv V x ≫ ·) (Category.id_comp (cellAt sq.hom V x))).trans hs)
  have : F.Faithful := stackActionQuotientAtlasMap_faithful T X.stack X.action V
  refine ⟨hm.symm, F.map_injective ?_⟩
  rw [eqToHom_map]
  exact (cancel_mono (eqToHom (congrArg F.obj hm))).mp
    (hn.trans (eqToHom_trans (congrArg F.obj hm.symm) (congrArg F.obj hm)).symm)

end HodgeAtoms
