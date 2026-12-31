module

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
/-- The test marking for an entire section diagram gives pointwise
isomorphisms over its prescribed base marking. -/
theorem pointedEvaluation_marked_iso_of_diagram {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (G : Grp (Over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {C : SchPseudofunctor.{0}} (W : C.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (s : B ⟶ E) (χ : B ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget C),
      let e := pointedQuotientEvaluationFunctor G A hF W s
      let D := coherentActionUnitLabelledDiagram A hF B e.val e.property.1
      let mark := Functor.isoWhiskerRight (eqToIso D.property) (Over.forget S) ≪≫ χ
      ∀ (p : C ⟶ sliceExtension F)
        (j : map p ⋙ sliceExtensionTotalComparison F ≅ D.val),
        (∀ x, (totalProj F).map (j.hom.app x) ≫ mark.hom.app x =
          (sliceExtensionTotalComparisonProjection F).hom.app ((map p).obj x)) →
      ∀ x,
        let w := W.obj x
        let V := w.base.base
        let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) V
          (s.app x) w.fiber
        ∃ e : (⟨V, y⟩ : F.CoGrothendieck) ≅
          (sliceExtensionTotalComparison F).obj ((map p).obj x),
          e.hom.base.left = χ.hom.app x ≫ eqToHom ((map p).obj x).fiber.2.symm := by
  intro H R B E s χ e D mark p j hj x
  exact pointedEvaluation_marked_iso G A hF W s x ((map p).obj x) (j.app x) (χ.hom.app x) (hj x)

/-- For a principal section and its stack map, the comparison on
tests is over the prescribed marking of the quotient. -/
theorem goodPairSectionEvaluationMarked {r : ℕ}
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
      let N := StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (p : StackInGroupoids.Hom (a.principalCover q).X N.X)
        (j : map p ⋙ sliceExtensionTotalComparison X.val ≅ D.val),
        (∀ x, (totalProj X.val).map (j.hom.app x) ≫ mark.hom.app x =
          (sliceExtensionTotalComparisonProjection X.val).hom.app ((map p).obj x)) →
      ∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let y := coherentEquivariantMap_at GTor(r) A ((torsorTotalSpace GTor(r)).obj w.base) V
          (sectionMap.app x) w.fiber
        ∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck X.val) ≅
          (sliceExtensionTotalComparison X.val).obj ((map p).obj x),
          e.hom.base.left = χ.hom.app x ≫ eqToHom ((map p).obj x).fiber.2.symm := by
  intro q P H c z W R t E χ ρs s _ _ _ B e D mark N p j hj
  exact pointedEvaluation_marked_iso_of_diagram GTor(r) A X.property.1 (z ⋙ W) s χ p j hj

end HodgeAtoms
