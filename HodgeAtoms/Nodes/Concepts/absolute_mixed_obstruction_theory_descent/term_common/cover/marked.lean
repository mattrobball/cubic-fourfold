module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.transition
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.coordinate
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.route.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.faithful_atlas
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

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

/-- Equal transitions of two torsors give equal group coordinates of two
overlaps whose group coordinates are those transitions. -/
private theorem groupCoordinates_eq_of_cech {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackOver S} {R R₁ R₂ : StackInGroupoids.{0}} (l₁ : St R ⟶ St R₁) (l₂ : St R ⟶ St R₂)
    {τ₁ : St R₁ ⟶ St (groupSchemeActionProduct G X).X}
    {τ₂ : St R₂ ⟶ St (groupSchemeActionProduct G X).X}
    {γ₁ : St R₁ ⟶ St (schemeStack G.left)} {γ₂ : St R₂ ⟶ St (schemeStack G.left)}
    (h₁ : τ₁.vcomp (actFst X.toBase) = γ₁) (h₂ : τ₂.vcomp (actFst X.toBase) = γ₂)
    (h : l₂.vcomp γ₂ = l₁.vcomp γ₁) :
    (l₂.vcomp τ₂).vcomp (actFst X.toBase) = (l₁.vcomp τ₁).vcomp (actFst X.toBase) := by
  subst h₁ h₂
  exact (hom_schemeStack_eq_of_iso (Bicategory.associator (B := SchPseudofunctor.{0}) l₂ τ₂
    (actFst X.toBase))).trans (h.trans (hom_schemeStack_eq_of_iso
      (Bicategory.associator (B := SchPseudofunctor.{0}) l₁ τ₁ (actFst X.toBase))).symm)

/-- On a common cover of two stable pairs with one projection to the original
stack, the marked transitions of the two principal covers agree. -/
theorem goodPairMarkedTransitionsAgree {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let I := EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension
    let atlas := (stackActionQuotientAtlasMap T X.stack X.action).left
    let u₀ := fun a : I => (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (StackOver.twoFibreProductSnd q a.classifying).left (schemeStackMap a.pair.torsorObject.π.left) :
        StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left))
    let t₀ := fun a : I => schemeStackMap a.pair.torsorObject.E.hom
    let cover := fun a : I => (a.principalProjection q).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp atlas) ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp atlas))
      (a c : I)
      (p₁ : StackInGroupoids.Hom (a.principalCover q).X M.X)
      (e₁ : (p₁ ≫ M.toBase : St (a.principalCover q).X ⟶ St (schemeStack S)) ≅ u₀ a ≫ t₀ a)
      (sq₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.principalCover q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        ((cover a).vcomp (a.toQuotient q).left) (p₁.vcomp atlas))
      (after₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct (cover a) (cover a)).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (cover a) (cover a)).vcomp p₁)
        ((a.cechActionTransition q M p₁ e₁).val.vcomp act.smul))
      (p₂ : StackInGroupoids.Hom (c.principalCover q).X M.X)
      (e₂ : (p₂ ≫ M.toBase : St (c.principalCover q).X ⟶ St (schemeStack S)) ≅ u₀ c ≫ t₀ c)
      (sq₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (c.principalCover q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        ((cover c).vcomp (c.toQuotient q).left) (p₂.vcomp atlas))
      (after₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackInGroupoids.twoFiberProduct (cover c) (cover c)).toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} (cover c) (cover c)).vcomp p₂)
        ((c.cechActionTransition q M p₂ e₂).val.vcomp act.smul)),
      IsTwoCartesianWithCell (a.toQuotient q).left atlas (cover a) p₁ sq₁ →
      a.atlasRouteEquality X act p₁ e₁ sq₁ after₁ actAtlasCell →
      c.atlasRouteEquality X act p₂ e₂ sq₂ after₂ actAtlasCell →
      let f₁ := (a.toQuotient q).left
      let f₂ := (c.toQuotient q).left
      ∀ {Z W : StackInGroupoids.{0}} {g₁ : St Z ⟶ St (a.mixed q).X} {g₂ : St Z ⟶ St (c.mixed q).X}
        {π : StackInGroupoids.Hom W Z} {u₁ : St W ⟶ St (a.principalCover q).X}
        {u₂ : St W ⟶ St (c.principalCover q).X}
        (χ : (g₁ ≫ f₁ : St Z ⟶ St (stackActionQuotient T X.stack X.action).X) ≅ g₂ ≫ f₂)
        (σ₁ : (π ≫ g₁ : St W ⟶ St (a.mixed q).X) ≅ u₁ ≫ cover a)
        (σ₂ : (π ≫ g₂ : St W ⟶ St (c.mixed q).X) ≅ u₂ ≫ cover c)
        (κ : (u₂ ≫ p₂ : St W ⟶ St M.X) ≅ u₁ ≫ p₁),
      (∀ V x, (atlas.app V).toFunctor.map (cellAt κ.hom V x) =
      cellAt sq₂.inv V ((u₂.app V).toFunctor.obj x) ≫
        (f₂.app V).toFunctor.map (cellAt σ₂.inv V x) ≫
        cellAt χ.inv V ((π.app V).toFunctor.obj x) ≫
        (f₁.app V).toFunctor.map (cellAt σ₁.hom V x) ≫
        cellAt sq₁.hom V ((u₁.app V).toFunctor.obj x)) →
      TransitionsAgree σ₁ σ₂ κ (a.markedActionOverlap q M act p₁ e₁ after₁)
        (c.markedActionOverlap q M act p₂ e₂ after₂) := by
  intro S T M q I atlas u₀ t₀ cover act cell a c p₁ e₁ sq₁ af₁ p₂ e₂ sq₂ af₂ hs₁ hr₁ hr₂ f₁ f₂
    Z W g₁ g₂ π u₁ u₂ χ σ₁ σ₂ κ hκ
  refine transitionsAgree_of_groupCoordinates
    (stackActionQuotientAtlasMap_faithful T X.stack X.action) cell sq₁ sq₂ χ σ₁ σ₂ κ hκ
    (a.markedActionOverlap q M act p₁ e₁ af₁) (c.markedActionOverlap q M act p₂ e₂ af₂)
    (markedActionOverlap_route X a act p₁ e₁ sq₁ af₁ cell hr₁)
    (markedActionOverlap_route X c act p₂ e₂ sq₂ af₂ cell hr₂) ?_
  intro l₁ l₂ a₁ b₁ a₂ b₂ hl₁ hl₂
  have hg := goodPairCommonGroupCoordinate X act cell a c p₁ e₁ sq₁ af₁ p₂ e₂ sq₂ af₂ hs₁ hr₁ hr₂
    χ σ₁ σ₂ κ hκ l₁ l₂ a₁ b₁ a₂ b₂ hl₁ hl₂
  exact groupCoordinates_eq_of_cech l₁ l₂ (markedActionOverlap_fst a q M act p₁ e₁ af₁)
    (markedActionOverlap_fst c q M act p₂ e₂ af₂) hg

end HodgeAtoms
