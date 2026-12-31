module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_strong
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_total
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- The vertical inclusion on stable maps is fully faithful on tests and
identifies the universal marked curves and maps to the target. -/
theorem verticalStableMapStrong {S B Y : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) (i : Fin n) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty (p ≫ b) n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      (∀ U, (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful) ∧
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
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom := by
  intro P Q A D
  obtain ⟨F, hf, hg, hb, hn, e, he, hk⟩ := verticalMarkedMapTotalFunctor p b n i
  let X := sliceExtensionTotalComparison A
  let := sliceExtensionTotalComparison_isEquivalence A
  let m : F ⋙ CoGrothendieck.forget D ≅ CoGrothendieck.forget A ⋙ Over.map b :=
    NatIso.ofComponents (fun x => eqToIso (hb x)) (fun f => hn f)
  let t : (X ⋙ F) ⋙ totalProj D ≅ CoGrothendieck.forget (sliceExtension A) :=
    Functor.isoWhiskerLeft X (Functor.isoWhiskerRight m (Over.forget S)) ≪≫
      sliceExtensionTotalComparisonProjection A
  have hD : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension D).obj ⟨U⟩) := by
    intro U
    apply sliceExtension_isGroupoid
    intro T
    constructor
    intro x y f
    exact (ObjectProperty.isoMk (Q.prop ⟨T⟩) (X := x) (Y := y) (Core.isoMk f.hom.iso)).isIso_hom
  obtain ⟨α, hα, c, hc⟩ := sliceExtensionStrongOfTotal hD (X ⋙ F) t
  let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
  let r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b :=
    Functor.isoWhiskerRight c (CoGrothendieck.forget D) ≪≫ Functor.isoWhiskerLeft X m
  refine ⟨α, hα, r, ?_, ?_⟩
  · intro x
    change ((c.hom.app x).base.left ≫ (eqToHom (hb (X.obj x))).left) ≫ _ = _
    rw [Category.assoc]
    exact hc x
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
    · erw [Category.assoc, k₁, ← Category.assoc, h₁, Category.assoc]
    · intro a
      change _ ≫ markedMapTotalCurveMap Q (c.hom.app x) ≫ (e (X.obj x)).hom = _
      erw [← Category.assoc, h₂, Category.assoc, k₂, ← Category.assoc]
    · change _ = (markedMapTotalCurveMap Q (c.hom.app x) ≫ (e (X.obj x)).hom) ≫ _
      rw [Category.assoc, ← k₃]
      exact h₃.symm

end HodgeAtoms.Stack
