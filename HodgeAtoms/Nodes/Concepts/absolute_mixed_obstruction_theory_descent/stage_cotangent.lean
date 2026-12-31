module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Flat base change for relative cotangent complexes with a specified
Cartesian cell and arbitrary presentations on the horizontal maps. -/
theorem cotangentDescent_isIso_of_flatCell {Z P B U : StackInGroupoids.{u}}
    (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P)
    (hB : IsAlgebraicStack B) (hU : IsAlgebraicStack U)
    {f : StackInGroupoids.Hom Z B} {u : StackInGroupoids.Hom P U}
    {cover : StackInGroupoids.Hom P Z} {b : StackInGroupoids.Hom U B}
    {cell : (cover ≫ f : P.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ u ≫ b}
    (hbFlat : IsRepresentableWith (HoldsViaSome @Flat) b)
    (hcartCell : IsTwoCartesianWithCell f b cover u cell) :
    ∀ (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation u),
      IsIso (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell A C).val := by
  obtain ⟨sq, hapex, hfst, hsnd, hcomm⟩ :=
    IsTwoCartesianWithCell.exists_square hcartCell
  have baseRepresentable : IsRepresentableWith (fun _ _ _ => True) b :=
    ⟨hbFlat.1, hbFlat.2.1, fun T v =>
      let ⟨R, _⟩ := hbFlat.2.2 T v
      ⟨R, trivial⟩⟩
  intro A C
  obtain ⟨_, _, _, _, cotangentIso⟩ :=
    HodgeAtoms.stackCotangentFlatBaseChange hZ hB hU f u b baseRepresentable cover cell
      (.inr hbFlat) (by
        intro T
        cases sq with
        | mk _ _ _ P' f₁ f₂ α equivalence =>
          dsimp only at hapex hfst hsnd hcomm
          subst P'
          cases hfst
          cases hsnd
          cases hcomm
          have componentEq : Pseudofunctor.StrongTrans.isoApp cell ⟨op T⟩ =
              { hom := cell.hom.as.app ⟨op T⟩
                inv := cell.inv.as.app ⟨op T⟩
                hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) cell.hom_inv_id
                inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) cell.inv_hom_id } :=
            Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom cell ⟨op T⟩)
          erw [← componentEq]
          exact equivalence (op T))
  exact cotangentIso A C inferInstance inferInstance

/-- The principal-cover square of the absolute mixed stage admits a flat base
change with a Cartesian cell, and the relative cotangent comparison over that
square is an isomorphism for every compatible pair of presentations. -/
theorem absoluteMixedStageCotangentIso {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v d)
    (hZ : IsDeligneMumford (a.mixed q).X)
    (hP : IsDeligneMumford (a.principalCover q).X)
    (hB : IsAlgebraicStack (a.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction).X)
    (hU : IsAlgebraicStack (schemeStack a.pair.torsorObject.E.left)) :
    let D := absoluteEdidinGrahamMixedSpaces q
    let f := ((D.inducedDiagram v d).stage a).left
    let W := (a.mixed D.baseAction).X
    let U := a.pair.torsorObject
    let P := (a.principalCover q).X
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let π := schemeStackMap U.π.left
    let u : StackInGroupoids.Hom P (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z π
    let cover := (a.principalProjection q).left
    ∃ (b : StackInGroupoids.Hom (schemeStack U.E.left) W)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅ π))
      (cell : (cover ≫ f : P.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ u ≫ b),
      IsRepresentableWith (HoldsViaSome @Flat) b ∧ IsTwoCartesianWithCell f b cover u cell ∧
        ∀ (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation u),
          IsIso (RelativeDmCotangentDescent hZ hP hB hU f u cover b cell A C).val := by
  intro D f W U P z π u cover
  obtain ⟨b, hb, cell, hbFlat, hcartCell⟩ := absoluteMixedBaseLift q a
  refine ⟨b, hb, cell, hbFlat, hcartCell, ?_⟩
  exact cotangentDescent_isIso_of_flatCell hZ hP hB hU hbFlat hcartCell

end HodgeAtoms.Stack
