module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex_total.api
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.stable_slice
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_groupoid

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Extend the prescribed slice comparison to absolute tests and transport
the natural isomorphism of the curves, markings and target maps. -/
theorem stableMapStrongBaseChange_of_slice {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀)
    (n : ℕ) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty q n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∀ β : A ⟶ (Over.map b).op.toPseudofunctor.comp D,
      let W := CoGrothendieck.map β ⋙ coGrothendieckPrecomp (Over.map b) D
      ∀ e : ∀ x, (W.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (W.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f) →
      (∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (W.obj x).fiber.obj.of.obj.curve.toBase ∧
        (∀ a, (W.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          x.fiber.obj.of.obj.curve.marking a) ∧
        (W.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (W.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom ≫ u) →
      ∀ (i : A ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension A))
        (j : D ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension D)),
        IsSliceInclusion.{1,0,0,1} A i → IsSliceInclusion.{1,0,0,1} D j →
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      Nonempty (i ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft α ≅
        β ≫ reindexSliceToRestriction b j) ∧
      let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∃ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) ∧
      ∃ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P (X.map f)) ∧
      ∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom ≫ u := by
  intro P Q A D β W e he hk i j hi hj
  let X := sliceExtensionTotalComparison A
  have hD : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension D).obj ⟨U⟩) := by
    intro U
    apply sliceExtension_isGroupoid
    intro T
    constructor
    intro x y f
    exact (ObjectProperty.isoMk (Q.prop ⟨T⟩) (X := x) (Y := y) (Core.isoMk f.hom.iso)).isIso_hom
  obtain ⟨α,⟨δ⟩⟩ := exists_extension_of_sliceInclusion hD hi (β ≫ reindexSliceToRestriction b j)
  obtain ⟨c,hc⟩ := sliceExtension_reindex_total b hi hj β α δ
  let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
  let r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b :=
    Functor.isoWhiskerRight c (CoGrothendieck.forget D)
  refine ⟨α, ⟨δ⟩, r, hc, ?_⟩
  let L : D.CoGrothendieck ⥤ Scheme.{0} :=
    { obj := fun x => x.fiber.obj.of.obj.curve.total
      map := fun f => markedMapTotalCurveMap Q f
      map_id := markedMapTotalCurveMap_id Q
      map_comp := markedMapTotalCurveMap_comp Q }
  refine ⟨fun x => L.mapIso (c.app x) ≪≫ e (X.obj x), ?_, ?_⟩
  · intro x y f
    change L.map (Z.map f) ≫ L.map (c.hom.app y) ≫ _ =
      (L.map (c.hom.app x) ≫ _) ≫ _
    rw [← Category.assoc, ← L.map_comp, c.hom.naturality, L.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (L.map (c.hom.app x) ≫ ·) (he (X.map f))
  · intro x
    obtain ⟨h₁, h₂, h₃⟩ := markedMapTotalCurveMap_comm Q (c.hom.app x)
    obtain ⟨k₁, k₂, k₃⟩ := hk (X.obj x)
    change (markedMapTotalCurveMap Q (c.hom.app x) ≫ _) ≫ _ = _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · erw [Category.assoc, k₁]
      exact h₁
    · intro a
      change _ ≫ markedMapTotalCurveMap Q (c.hom.app x) ≫ (e (X.obj x)).hom = _
      erw [← Category.assoc, h₂, Category.assoc, k₂]
      rfl
    · change _ = (markedMapTotalCurveMap Q (c.hom.app x) ≫ (e (X.obj x)).hom) ≫ _
      rw [Category.assoc, ← k₃]
      exact h₃.symm

end HodgeAtoms.Stack
