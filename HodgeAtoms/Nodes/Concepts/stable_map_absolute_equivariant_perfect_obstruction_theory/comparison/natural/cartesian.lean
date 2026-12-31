module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.family
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_natural
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.natural.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.cartesian
public meta import HodgeAtoms.Blueprint.Attr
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
/-- The associated target carries a natural mixed stable-map family with a chart: a map from the
principal cover to the stack of stable maps to the fibre whose square over the total space of the
torsor is 2-Cartesian, and for which the family on the cover is the family of maps to the
associated bundle. -/
theorem naturalMixedStableMap_exists_cartesian
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.torsorObject.act
    let U := a.pair.torsorObject.E
    let N := StackOver.ofSlice M.stack.val M.stack.property.1 M.stack.property.2
    let w : (a.principalCover q).X.toSchPseudofunctor ⟶ (schemeStack U.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := U))
      ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Y cover →
    ∃ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q a.classifying).left) ∧
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ ∧
      ∃ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension M.stack.val,
        IsTwoCartesian (A := (a.principalCover q).X) (B := N.X) (C := schemeStack U.left)
          (D := schemeStack S) p w N.toBase (schemeStackMap U.hom) ∧
        mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
          (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ := by
  intro M q U N w ha
  refine goodPairMarkedSection_cartesian_of_test a M.stack M.action _
    (mixedSectionFamily_restrictGroup X T hT ρ n β a Y cover ha) ?_ _ ?_
  · intro p₀ p hsq hval
    obtain ⟨c, hc⟩ := exists_twoCartesianCell hsq
    refine mixedPrincipalNatural X n β U p₀ w c hc p₀ p (fun x => ((map p₀).obj x).fiber.2)
      (fun x => ((map p).obj x).fiber.2) (fun x => ?_)
    obtain ⟨e, h, he⟩ := hval x
    exact ⟨e, he⟩
  · intro ρs s hρ hs hu p hb hsq hat he
    exact ⟨hb.choose, hb.choose_spec.1, naturalMixedStableMap_of_curveComparison X T hT ρ n β a Y
      cover hb.choose ρs s hρ hs hu p hat he hb.choose_spec.2, p, hsq, hb.choose_spec.2⟩

end HodgeAtoms
