module
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.neutral_presentation.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.labelled_test.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labelled_cell
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labelled_cell
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_test
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_square_parameter
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_unit.api
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension sliceExtensionTotalComparison stackActionQuotientForget
/-- The labelled atlas chart satisfies the universal section test for the given projection. -/
theorem mixedLabelledSectionTest {r : ℕ}
    (X : AffineEquivariantDMStack ℂ r) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
    ∀ {i : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r i X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (_ : HasLabelledAtlasCell X act actAtlasCell a p e sqAtlas)
      (R₀ : (P.X.toSchPseudofunctor ⟶ sliceExtension X.stack.val) → Prop),
      let a₀ : EdidinGrahamStablePair (K := ℂ) r 1 0 :=
        ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
      goodPairSectionTest a₀ X.stack X.action R₀ → R₀ p := by
  intro S T M q act cell i a P U z u t cover p e sqAtlas h
  refine h.elim fun n h => h.elim fun E h => h.elim fun _ h => h.elim fun β hb => ?_
  refine (mixedNeutralPresentation X n E β hb.2.2.2.1).elim fun N hN => ?_
  exact mixedAtlasSectionOfUnit X a p e sqAtlas n E β N hN.1 hN.2 hb.2.2.2.2

end HodgeAtoms
