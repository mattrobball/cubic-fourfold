module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.assembly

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
/-- Test a property on realizations of a pointed diagram which respect
the given marking of its underlying test schemes. -/
def pointedEvaluationDiagramTest
    (G : Grp (Over S)) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : SchPseudofunctor.{0}} (W : C.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (_s : B ⟶ E) (_χ : B ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget C),
      ((C ⟶ sliceExtension X.val) → Prop) → Prop := by
  intro H R B E sectionMap χ R₀
  exact
      let e := pointedQuotientEvaluationFunctor G A X.property.1 W sectionMap
      let D := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
      let mark : D.val ⋙ totalProj X.val ≅ Pseudofunctor.CoGrothendieck.forget C :=
        Functor.isoWhiskerRight (eqToIso D.property) (Over.forget S) ≪≫ χ
      ∀ (p : C ⟶ sliceExtension X.val)
        (j : map p ⋙ sliceExtensionTotalComparison X.val ≅ D.val),
        (∀ x, (totalProj X.val).map (j.hom.app x) ≫ mark.hom.app x =
          (sliceExtensionTotalComparisonProjection X.val).hom.app ((map p).obj x)) →
      R₀ p

/-- A property of a map on the principal chart holds for the evaluation
of the quotient diagram at any classified section. -/
def goodPairSectionTest {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val)
    (R₀ : ((a.principalCover (stackActionQuotientForget GTor(r) X A)).X.toSchPseudofunctor ⟶
      sliceExtension X.val) → Prop) : Prop :=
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
      pointedEvaluationDiagramTest GTor(r) X A (z ⋙ W) sectionMap χ R₀

/-- Apply the principal chart test while keeping the atlas and point
comparisons on that very chart. -/
theorem goodPairMarkedSection_of_test {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val) :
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
    ∀ R₀ : ((a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val) → Prop,
    goodPairSectionTest a X A R₀ →
    ∀ L : Prop,
    (∀ (ρs : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) →
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ →
      (∀ x, (sectionMap.app x ≫ E.map (ρs.app (z.obj x))).left =
        χ.hom.app x ≫ x.fiber.snd.down.as) →
      ∀ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val,
      R₀ p →
      Nonempty (((a.principalProjection q).left ≫ (a.toQuotient q).left :
          (a.principalCover q).X.toSchPseudofunctor ⟶
            (stackActionQuotient GTor(r) X A).X.toSchPseudofunctor) ≅
        (p ≫ (stackActionQuotientAtlasMap GTor(r) X A).left)) →
      (∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let y := coherentEquivariantMap_at GTor(r) A ((torsorTotalSpace GTor(r)).obj w.base) V
          (sectionMap.app x) w.fiber
        ∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck X.val) ≅
          (sliceExtensionTotalComparison X.val).obj ((map p).obj x),
          e.hom.base.left = χ.hom.app x ≫ eqToHom ((map p).obj x).fiber.2.symm) → L) → L := by
  refine fun R₀ ht L step => goodPairMarkedSection_induction a X A L ?_
  refine fun ρs s hρ hs hu p j hj ha he =>
    step ρs s hρ hs hu p ?_ ha he
  exact ht ρs s hρ hs hu p j hj

/-- A family built on the section chart with the specified curve and target
comparison satisfies the mixed naturality condition. Keep any further
property of that same family, for instance its obstruction square. -/
theorem naturalMixedStableMap_of_section_family (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (Q : ((a.mixed (stackActionQuotientForget GTor(r) (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor ⟶
        sliceExtension (stableMapSlicePseudofunctor Y.hom n)) → Prop) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.action
    let U := a.pair.torsorObject.E
    goodPairSectionTest a M.stack M.action (fun p =>
      ∃ Φ, Q Φ ∧
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ) →
      ∃ Φ, Q Φ ∧ IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ := by
  refine fun ht => goodPairMarkedSection_of_test a
    (stableMapEquivariantChowStack X T hT n β ρ).stack
    (stableMapEquivariantChowStack X T hT n β ρ).action _ ht _ ?_
  refine fun ρs s hρ hs hu p hb ha he => ⟨hb.choose, hb.choose_spec.1, ?_⟩
  exact naturalMixedStableMap_of_curveComparison X T hT ρ n β a
    Y cover hb.choose ρs s hρ hs hu p ha he hb.choose_spec.2

end HodgeAtoms
