module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pointed.marked
public import HodgeAtoms.Nodes.Concepts.good_pair_universal_torsor_section
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.principal_atlas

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
/-- A property that holds on the principal chart for all classified sections holds for the map given
by the values at any classified section. -/
theorem goodPairSectionTest_apply {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val) 
    (R₀ : ((a.principalCover (stackActionQuotientForget GTor(r) X A)).X.toSchPseudofunctor ⟶
      sliceExtension X.val) → Prop) (ht : goodPairSectionTest a X A R₀) :
    let q := stackActionQuotientForget GTor(r) X A
    let P := stackActionQuotientSlicePresentation GTor(r) X A
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking GTor(r) X A).val
    ∀ (ρs : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) →
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ →
      (∀ x, (sectionMap.app x ≫ E.map (ρs.app (z.obj x))).left =
        χ.hom.app x ≫ x.fiber.snd.down.as) →
      let B := (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H
      let e := pointedQuotientEvaluationFunctor GTor(r) A X.property.1 (z ⋙ W) sectionMap
      let D := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
      let mark : D.val ⋙ totalProj X.val ≅ Pseudofunctor.CoGrothendieck.forget (a.principalCover q).X.toSchPseudofunctor :=
        Functor.isoWhiskerRight (eqToIso D.property) (Over.forget S) ≪≫ χ
      ∀ (p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val)
        (j : map p ⋙ sliceExtensionTotalComparison X.val ≅ D.val),
        (∀ x, (totalProj X.val).map (j.hom.app x) ≫ mark.hom.app x =
          (sliceExtensionTotalComparisonProjection X.val).hom.app ((map p).obj x)) →
      R₀ p := by
  exact ht

end HodgeAtoms
