module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.good_pair_atlas
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_cartesian
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_cotangent
import HodgeAtoms.Nodes.Concepts.good_pair_original_cotangent_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# The torsor of a good pair over a mixed stage

The principal cover of a mixed stage is at the same time the pullback of the atlas of the action
quotient and the product of the stack with the torsor, and both squares are cotangent-flat.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On every mixed stage of an affine equivariant Deligne-Mumford stack, the principal cover has
its two Cartesian squares, and both comparisons of relative cotangent complexes are isomorphisms. -/
theorem goodPairTorsorGeometry {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let hX := X.isDM.1
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
      (hB : IsAlgebraicStack (a.mixed D.baseAction).X),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    let hZ := ((X.comparisons v).mixedDM a).1
    let hU := (schemeStack_isDeligneMumford U.E.left).isAlgebraicStack
    let f := ((D.inducedDiagram v X.toStackOver.chowDimension).stage a).left
    ∃ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (b : StackInGroupoids.Hom (schemeStack U.E.left) (a.mixed D.baseAction).X)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap U.π.left))
      (cell : (cover ≫ f : P.X.toSchPseudofunctor ⟶ (a.mixed D.baseAction).X.toSchPseudofunctor) ≅ u ≫ b)
      (hP : IsDeligneMumford P.X)
      (C : RelativeDmCotangentPresentation u),
      IsTwoCartesian cover p (a.toQuotient q).left (stackActionQuotientAtlasMap T X.stack X.action).left ∧
      IsTwoCartesian p u M.toBase t ∧
      (∀ A : RelativeDmCotangentPresentation f,
        IsIso (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell A C).val) ∧
      ∀ C₀ : RelativeDmCotangentPresentation M.toBase,
        IsIso (RelativeDmCotangentDescent hX hP hS hU M.toBase u p t e C₀ C).val := by
  intro S T M hX hS q D a hB P U z u t cover hZ hU f
  obtain ⟨τ, hτ, hmark⟩ := stackActionQuotientAtlasMap_cartesian T X.stack X.action
  obtain ⟨p, sqAtlas, e, h₁, h₂⟩ := goodPairAtlasCartesian a q (X := M)
    (stackActionQuotientAtlasMap T X.stack X.action).left τ hτ (hmark S (𝟙 S))
  obtain ⟨s₁, a₁, b₁, c₁, -⟩ := h₁.exists_square
  obtain ⟨s₂, a₂, b₂, c₂, d₂⟩ := h₂.exists_square
  obtain ⟨hP, hiso⟩ := goodPairOriginalCotangentBaseChange a q M hX p e s₂ a₂ b₂ c₂ d₂
  obtain ⟨b, hb, cell, -, -, hcot⟩ := absoluteMixedStageCotangentIso q a hZ hP hB hU
  let C : RelativeDmCotangentPresentation u := RelativeDmCotangentPresentation.ofSmoothAtlas hP hU
    (Classical.choice hU.nonempty_smoothAtlas)
  exact ⟨p, e, b, hb, cell, hP, C, ⟨s₁, a₁, b₁, c₁⟩, ⟨s₂, a₂, b₂, c₂⟩, fun A => hcot A C,
    fun C₀ => hiso C₀ C⟩

end HodgeAtoms
