module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.inputs
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.glue
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_cotangent
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

/-- Two termwise marked descents for the same multiplicative atlas cell
have a presented source comparison on the common stage with compatible
obstruction arrows on the pulled-back principal cover. -/
theorem absoluteMixedTermCommon {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action)
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T.X.hom)),
      ∀ i : ℤ,
        let δ := D.inducedDiagram i X.toStackOver.chowDimension
        let I := EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension
        let B := fun a : I => (absoluteMixedStageBase_smoothAlgebraicStack (q := q) a).1
        ∀ (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
        ActionAtlasMultiplicative (X := M) act
          (stackActionQuotientAtlasMap T X.stack X.action).left actAtlasCell →
        ∀ (n : (schemeStack S).toSchPseudofunctor ⟶
            (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
          (neutralCell : ((stackActionQuotientAtlasMap T X.stack X.action).left ≫ q.left :
            M.X.toSchPseudofunctor ⟶
              (quotientStackOver T.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) ≅ M.toBase ≫ n),
        IsTwoCartesianWithCell q.left n
          (stackActionQuotientAtlasMap T X.stack X.action).left M.toBase neutralCell →
        ∀ (a c : I)
          (N : AbsoluteMixedStageModel (δ.stage a).left
            ((X.comparisons i).mixedDM a).1 (B a) (a.principalProjection q).left)
          (M' : AbsoluteMixedStageModel (δ.stage c).left
            ((X.comparisons i).mixedDM c).1 (B c) (c.principalProjection q).left),
          IsTermwiseMixedStage (v := i) X actAtlasCell n neutralCell E a (δ.stage a).left (B a) N →
          IsTermwiseMixedStage (v := i) X actAtlasCell n neutralCell E c (δ.stage c).left (B c) M' →
          ∀ (hW : IsDeligneMumford
            (StackOver.twoFibreProduct (a.commonFst c q) (a.principalProjection q)).X),
            AbsoluteMixedStageModel.onCommonCover
            (p := δ.stage a) (q := δ.stage c) (t := δ.common a c)
            N M' ((X.comparisons i).comparisonDM a c).1
            (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1
            (a.commonFst c q) (a.commonFst c D.baseAction)
            (a.commonSnd c q) (a.commonSnd c D.baseAction) (δ.fstCell a c) (δ.sndCell a c)
            (StackOver.twoFibreProductFst (a.commonFst c q) (a.principalProjection q)).left hW := by
  intro S T M base hS hGX hGS q D act hact actS hb m E i δ I B cell hmul n nc hn a c N M' hNa hMc hW
  obtain ⟨p₁, e₁, b₁, ⟨hb₁⟩, k₁, sq₁, af₁, C₁, hs₁, ht₁, htr₁, hr₁, _, hco₁⟩ := hNa
  obtain ⟨p₂, e₂, b₂, ⟨hb₂⟩, k₂, sq₂, af₂, C₂, hs₂, ht₂, htr₂, hr₂, _, hco₂⟩ := hMc
  obtain ⟨v, σ₁, σ₂, κ, hO, V, hV, h, b', cell', ρ₁, ρ₂, hflat, hcart, ⟨x₁⟩, ⟨x₂⟩, ⟨y₁⟩, ⟨y₂⟩, ⟨z⟩⟩ :=
    goodPairCommonMarkedCover X act hact cell hmul n nc hn a c p₁ e₁ sq₁ af₁ p₂ e₂ sq₂ af₂
      hs₁ ht₁ htr₁ hr₁ hs₂ ht₂ htr₂ hr₂
  let hZ := ((X.comparisons i).comparisonDM a c).1
  let hD := (absoluteMixedCommonBase_smoothAlgebraicStack q a c).1
  obtain ⟨hπ, A, l, he, hsu⟩ := goodPairCommonLiftAtlas q a c hZ
  have hU₁ := (schemeStack_isDeligneMumford a.pair.torsorObject.E.left).isAlgebraicStack
  have hU₂ := (schemeStack_isDeligneMumford c.pair.torsorObject.E.left).isAlgebraicStack
  obtain ⟨β₁⟩ := (absoluteMixedStageBase_cells q a (b' ≫ (a.commonFst c D.baseAction).left)
    (ρ₁ ≫ b₁)).2 (nonempty_liftFactor y₁ hb₁)
  obtain ⟨β₂⟩ := (absoluteMixedStageBase_cells q c (b' ≫ (a.commonSnd c D.baseAction).left)
    (ρ₂ ≫ b₂)).2 (nonempty_liftFactor y₂ hb₂)
  exact AbsoluteMixedStageModel.onCommonCover_of_termwise X.isDM.1 hGX E N M' hZ hD
    (a.commonFst c q) (a.commonFst c D.baseAction) (a.commonSnd c q) (a.commonSnd c D.baseAction)
    (δ.fstCell a c) (δ.sndCell a c) _ hW hπ l he hsu hU₁ hU₂ k₁ e₁ C₁ k₂ e₂ C₂ hco₁ hco₂
    cell' hV hflat hcart x₁ x₂ σ₁ σ₂ β₁ β₂ z
    (absoluteMixedStageBase_cells q a _ _).1 (absoluteMixedStageBase_cells q c _ _).1 κ hO

end HodgeAtoms
