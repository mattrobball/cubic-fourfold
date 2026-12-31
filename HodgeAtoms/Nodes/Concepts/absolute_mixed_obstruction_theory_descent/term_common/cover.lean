module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.induced
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.cell
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.base
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.common
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.marked
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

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

/-- The common principal cover of two stable pairs, for one fixed atlas cell
and one fixed neutral square. It maps to both principal covers with one
projection to the original stack, the two marked transitions agree on its
overlap, and it is the flat base change of a cover of the common stage base. -/
theorem goodPairCommonMarkedCover {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {i : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let δ := D.inducedDiagram i X.toStackOver.chowDimension
    let I := EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension
    let atlas := (stackActionQuotientAtlasMap T X.stack X.action).left
    let u₀ := fun a : I => (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (StackOver.twoFibreProductSnd q a.classifying).left (schemeStackMap a.pair.torsorObject.π.left) :
        StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left))
    let t₀ := fun a : I => schemeStackMap a.pair.torsorObject.E.hom
    let cover := fun a : I => (a.principalProjection q).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp atlas) ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp atlas)),
      ActionAtlasMultiplicative (X := M) act atlas actAtlasCell →
      ∀ (n : (schemeStack S).toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
        (neutralCell : (atlas ≫ q.left : M.X.toSchPseudofunctor ⟶
          (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n),
      IsTwoCartesianWithCell q.left n atlas M.toBase neutralCell →
      ∀ (a c : I)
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
      IsTwoCartesianWithCell M.toBase (t₀ a) p₁ (u₀ a) e₁ →
      (∃ triv : (t₀ a ≫ n : St (schemeStack a.pair.torsorObject.E.left) ⟶
          St (quotientStackOver T.X (Over.mk (𝟙 S))).X) ≅
            schemeStackMap a.pair.torsorObject.π.left ≫ a.classifying.left,
        IsTwoCartesianWithCell (F := schemeStack S)
          (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
          (F' := schemeStack a.pair.torsorObject.E.left) (X' := schemeStack a.pair.quotient.left)
          n a.classifying.left (t₀ a) (schemeStackMap a.pair.torsorObject.π.left) triv ∧
        IsAtlasMarkedByTorsor sq₁ neutralCell e₁ triv
          (twoFibreProductComm.{0, 1} (StackOver.twoFibreProductSnd q a.classifying).left
            (schemeStackMap a.pair.torsorObject.π.left))
          (twoFibreProductComm.{0, 1} q.left a.classifying.left)) →
      a.atlasRouteEquality X act p₁ e₁ sq₁ after₁ actAtlasCell →
      IsTwoCartesianWithCell (c.toQuotient q).left atlas (cover c) p₂ sq₂ →
      IsTwoCartesianWithCell M.toBase (t₀ c) p₂ (u₀ c) e₂ →
      (∃ triv : (t₀ c ≫ n : St (schemeStack c.pair.torsorObject.E.left) ⟶
          St (quotientStackOver T.X (Over.mk (𝟙 S))).X) ≅
            schemeStackMap c.pair.torsorObject.π.left ≫ c.classifying.left,
        IsTwoCartesianWithCell (F := schemeStack S)
          (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X)
          (F' := schemeStack c.pair.torsorObject.E.left) (X' := schemeStack c.pair.quotient.left)
          n c.classifying.left (t₀ c) (schemeStackMap c.pair.torsorObject.π.left) triv ∧
        IsAtlasMarkedByTorsor sq₂ neutralCell e₂ triv
          (twoFibreProductComm.{0, 1} (StackOver.twoFibreProductSnd q c.classifying).left
            (schemeStackMap c.pair.torsorObject.π.left))
          (twoFibreProductComm.{0, 1} q.left c.classifying.left)) →
      c.atlasRouteEquality X act p₂ e₂ sq₂ after₂ actAtlasCell →
      let W := StackOver.twoFibreProduct (a.commonFst c q) (a.principalProjection q)
      let π := (StackOver.twoFibreProductFst (a.commonFst c q) (a.principalProjection q)).left
      let u := (StackOver.twoFibreProductSnd (a.commonFst c q) (a.principalProjection q)).left
      let O₁ := a.markedActionOverlap q M act p₁ e₁ after₁
      let O₂ := c.markedActionOverlap q M act p₂ e₂ after₂
      let Dac := (a.common c D.baseAction).X
      ∃ (v : StackInGroupoids.Hom W.X (c.principalCover q).X)
        (σ₁ : (π ≫ (a.commonFst c q).left : St W.X ⟶ St (a.mixed q).X) ≅ u ≫ cover a)
        (σ₂ : (π ≫ (a.commonSnd c q).left : St W.X ⟶ St (c.mixed q).X) ≅ v ≫ cover c)
        (κ : (v ≫ p₂ : St W.X ⟶ St M.X) ≅ u ≫ p₁),
        TransitionsAgree σ₁ σ₂ κ O₁ O₂ ∧
        ∃ (V : StackInGroupoids.{0}) (_ : IsAlgebraicStack V) (h : StackInGroupoids.Hom W.X V)
          (b' : StackInGroupoids.Hom V Dac)
          (cell : (π ≫ (δ.common a c).left : St W.X ⟶ St Dac) ≅ h ≫ b')
          (ρ₁ : StackInGroupoids.Hom V (schemeStack a.pair.torsorObject.E.left))
          (ρ₂ : StackInGroupoids.Hom V (schemeStack c.pair.torsorObject.E.left)),
          IsRepresentableWith (HoldsViaSome @Flat) b' ∧
          IsTwoCartesianWithCell (δ.common a c).left b' π h cell ∧
          Nonempty ((u ≫ u₀ a : St W.X ⟶ St (schemeStack a.pair.torsorObject.E.left)) ≅ h ≫ ρ₁) ∧
          Nonempty ((v ≫ u₀ c : St W.X ⟶ St (schemeStack c.pair.torsorObject.E.left)) ≅ h ≫ ρ₂) ∧
          Nonempty (((b' ≫ (a.commonFst c D.baseAction).left) ≫
              (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
                St V ⟶ St (schemeStack a.pair.quotient.left)) ≅
            ρ₁ ≫ schemeStackMap a.pair.torsorObject.π.left) ∧
          Nonempty (((b' ≫ (a.commonSnd c D.baseAction).left) ≫
              (StackOver.twoFibreProductSnd D.baseAction c.classifying).left :
                St V ⟶ St (schemeStack c.pair.quotient.left)) ≅
            ρ₂ ≫ schemeStackMap c.pair.torsorObject.π.left) ∧
          Nonempty ((ρ₂ ≫ t₀ c : St V ⟶ St (schemeStack S)) ≅ ρ₁ ≫ t₀ a) := by
  intro S T M q D δ I atlas u₀ t₀ cover act _ cell _ n nc hn a c p₁ e₁ sq₁ af₁ p₂ e₂ sq₂ af₂
    hs₁ _ h₁ hr₁ _ _ h₂ hr₂ W π u O₁ O₂ Dac
  obtain ⟨triv₁, hT₁, hm₁⟩ := h₁
  obtain ⟨triv₂, hT₂, hm₂⟩ := h₂
  obtain ⟨V, hV, b', ρ₁, ρ₂, y₁, y₂, ζ, hflat, hVc, hζ⟩ :=
    goodPairCommonBaseCover q a c (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1
      n triv₁ triv₂ hT₁ hT₂
  obtain ⟨E₁⟩ := nonempty_stageFactor (δ.stageTorsor a) (δ.fstCell a c)
  obtain ⟨E₂⟩ := nonempty_stageFactor (δ.stageTorsor c) (δ.sndCell a c)
  let g₁ : St (a.common c q).X ⟶ St (a.mixed q).X := (a.commonFst c q).left
  let g₂ : St (a.common c q).X ⟶ St (c.mixed q).X := (a.commonSnd c q).left
  let f₁ : St (a.mixed q).X ⟶ St (stackActionQuotient T X.stack X.action).X := (a.toQuotient q).left
  let f₂ : St (c.mixed q).X ⟶ St (stackActionQuotient T X.stack X.action).X := (c.toQuotient q).left
  let χ : g₁ ≫ f₁ ≅ g₂ ≫ f₂ := twoFibreProductComm.{0, 1} f₁ f₂
  let σ₁ : (π ≫ g₁ : St W.X ⟶ St (a.mixed q).X) ≅ u ≫ cover a :=
    twoFibreProductComm.{0, 1} g₁ (cover a)
  have hcart : ∀ b : I, IsTwoCartesianWithCell (F := (b.mixed q).X)
      (X := schemeStack b.pair.quotient.left) (F' := (b.principalCover q).X)
      (X' := schemeStack b.pair.torsorObject.E.left)
      (StackOver.twoFibreProductSnd q b.classifying).left
      (schemeStackMap b.pair.torsorObject.π.left) (cover b) (u₀ b)
      (twoFibreProductComm.{0, 1} (StackOver.twoFibreProductSnd q b.classifying).left
        (schemeStackMap b.pair.torsorObject.π.left)) := fun b =>
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare
      (StackOver.twoFibreProductSnd q b.classifying).left
      (schemeStackMap b.pair.torsorObject.π.left)) rfl HEq.rfl HEq.rfl HEq.rfl
  have hW : IsTwoCartesianWithCell (F := (a.common c q).X) (X := (a.mixed q).X) (F' := W.X)
      (X' := (a.principalCover q).X) (a.commonFst c q).left (cover a) π u σ₁ :=
    IsTwoCartesianWithCell.of_square
      (stackTwoFibreProductCartesianSquare (a.commonFst c q).left (cover a))
      rfl HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨v, σ₂, κ, h, cell', hκ, hsq, x₁, x₂⟩ := exists_commonCoverData (Z := (a.common c q).X)
    (W := W.X) (g₁ := g₁) (g₂ := g₂) hn hm₁ hm₂ (hcart a) (hcart c) χ σ₁ hW E₁ E₂ (commonClassifyingCell D.baseAction a c)
    (fun R x => (inducedDiagram_commonClassifyingCell D a c E₁ E₂ R x).trans
      (congrArg (· ≫ _) (commonClassifyingCell_app q a c R x))) y₁ y₂ ζ hVc hζ
  exact ⟨v, σ₁, σ₂, κ, goodPairMarkedTransitionsAgree X act cell a c p₁ e₁ sq₁ af₁ p₂ e₂ sq₂ af₂
    hs₁ hr₁ hr₂ χ σ₁ σ₂ κ hκ, V, hV, h, b', cell', ρ₁, ρ₂, hflat, hsq, x₁, x₂,
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) b' (a.commonFst c D.baseAction).left
      (StackOver.twoFibreProductSnd D.baseAction a.classifying).left ≪≫ y₁⟩,
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) b' (a.commonSnd c D.baseAction).left
      (StackOver.twoFibreProductSnd D.baseAction c.classifying).left ≪≫ y₂⟩, ⟨ζ⟩⟩

end HodgeAtoms
