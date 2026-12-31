module
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.natural_test.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.labelled_section.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labelled_cell
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.natural.api
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking

variable (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))

include hT in
/-- On a principal chart presented by the atlas the family and curve comparison
come from the same marked section. -/
theorem mixedNaturalSectionTest
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    letI := degreeStableMapProperty_isClosed X n β
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    let U := a.pair.torsorObject.E
    goodPairSectionTest a M.stack M.action (fun p =>
      Nonempty (((a.principalProjection q).left ≫ (a.toQuotient q).left :
            (a.principalCover q).X.toSchPseudofunctor ⟶
              (stackActionQuotient GTor(r) M.stack M.action).X.toSchPseudofunctor) ≅
          (p ≫ (stackActionQuotientAtlasMap GTor(r) M.stack M.action).left)) →
      ∀ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ →
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ) := by
  let M := stableMapEquivariantChowStack X T hT n β ρ
  refine goodPairSectionTest_of_markedEvaluation a M.stack M.action _ ?_
  refine fun ρs s hρ hs hu p he hsq Φ hc => ?_
  exact naturalMixedStableMap_of_curveComparison X T hT ρ n β a Y cover Φ
    ρs s hρ hs hu p hsq he hc

include hT in
/-- The mixed stable-map family is natural and agrees with the curve
of the given labelled atlas on the principal cover. -/
theorem mixedLabelledCurveComparison :
    let K := stableMapEquivariantChowStack X T hT n β ρ
    let M := K.toStackOver
    let G := GTor(r)
    let q := stackActionQuotientForget G K.stack K.action
    ∀ (act : DmStackGroupAction (G := G.X) M.X M.toBase)
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct G.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient G K.stack K.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap G K.stack K.action).left)
        ((groupSchemeActionProjectionPseudofunctor G.X M).vcomp
          (stackActionQuotientAtlasMap G K.stack K.action).left)),
    ∀ {i : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r i K.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let proj := (a.principalProjection q).left
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient G K.stack K.action).X.toSchPseudofunctor))
        (proj.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap G K.stack K.action).left))
      (_ : HasLabelledAtlasCell K act actAtlasCell a p e sqAtlas)
      (Y : Over a.pair.quotient.left)
      (cover : U.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y),
    letI := U.act
    IsAlgebraicAssociatedBundle (ModObj.smul (M := G.X) (X := U.E))
      ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) U.π Y cover →
    ∃ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅ z) ∧
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ ∧
      mixedSectionCurveComparison X n β a.pair.quotient.hom U.E Y cover proj
        (fun x => x.fiber.snd.down.as) p Φ := by
  intro K M G q act cell i a P U z u t proj p e sqAtlas h Y cover ha
  let a₀ : EdidinGrahamStablePair (K := ℂ) r 1 0 :=
    ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
  have ev := mixedLabelledSectionTest K act cell a p e sqAtlas h
  have hf := ev _ (mixedSectionFamily_restrictGroup X T hT ρ n β a₀ Y cover ha)
  have hn := ev _ (mixedNaturalSectionTest X T hT ρ n β a₀ Y cover)
  exact hf.elim fun Φ hΦ => ⟨Φ, hΦ.1, hn ⟨sqAtlas⟩ Φ hΦ.2, hΦ.2⟩

end HodgeAtoms
