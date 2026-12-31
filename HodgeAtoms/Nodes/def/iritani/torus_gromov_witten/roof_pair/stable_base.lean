module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_strong
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_marked_section
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Postcompose a stable map with a cartesian change of target and base.
The diagram retains the curve and all markings, including when there are none. -/
theorem stableMapTotalBaseChange {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀)
    (sq : IsPullback u p q b) (n : ℕ) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty q n
    ∃ F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck,
      ∃ hb : ∀ x, (F.obj x).base = (Over.map b).obj x.base,
      (∀ {x y} (f : x ⟶ y), (F.map f).base ≫ eqToHom (hb y) =
        eqToHom (hb x) ≫ (Over.map b).map f.base) ∧
      ∃ e : ∀ x, (F.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (F.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f) ∧
      ∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (F.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (hb x)).left ∧
        (∀ a, (F.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (eqToHom (hb x)).left ≫ x.fiber.obj.of.obj.curve.marking a) ∧
        (F.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (F.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom ≫ u := by
  intro P Q
  let j (x : P.fullsubcategory.CoGrothendieck) :
      pullback p x.base.hom ⟶ pullback q (x.base.hom ≫ b) :=
    pullback.lift (pullback.fst p x.base.hom ≫ u) (pullback.snd p x.base.hom)
      (by rw [Category.assoc, sq.w, ← Category.assoc, pullback.condition, Category.assoc])
  have hj (x) := show j x ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _
  have hu₀ (x) := show j x ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _
  have hmono (x) : Mono (j x) := by
    constructor
    intro W a c h
    have hs : a ≫ pullback.snd p x.base.hom = c ≫ pullback.snd p x.base.hom := by
      rw [← hj x, ← Category.assoc, h, Category.assoc]
    apply pullback.hom_ext _ hs
    apply sq.hom_ext
    · rw [Category.assoc, Category.assoc, ← hu₀ x, ← Category.assoc, h, Category.assoc]
    · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, hs, Category.assoc]
  let X (x : P.fullsubcategory.CoGrothendieck) : Q.fullsubcategory.CoGrothendieck :=
    ⟨(Over.map b).obj x.base, ⟨⟨⟨x.fiber.obj.of.obj.postcomp (j x) (hj x), x.fiber.obj.of.property⟩⟩,
      (PrestableMap.isStableMap_postcomp_iff _ (j x) (hj x)).mpr x.fiber.property⟩⟩
  have hx (x) : (X x).fiber.obj.of.obj.map ≫ pullback.fst q (X x).base.hom =
      x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom ≫ u := by
    change (x.fiber.obj.of.obj.map ≫ j x) ≫ pullback.fst q (x.base.hom ≫ b) = _
    rw [Category.assoc, hu₀]
  have lift (x y : P.fullsubcategory.CoGrothendieck) (f : x ⟶ y) : ∃ g : X x ⟶ X y, g.base = (Over.map b).map f.base ∧
      markedMapTotalCurveMap Q g = markedMapTotalCurveMap P f := by
    have h := (exists_markedMapTotalCurveMap_iff P f.base (markedMapTotalCurveMap P f)).mp
      ⟨f, rfl, rfl⟩
    apply (exists_markedMapTotalCurveMap_iff Q _ _).mpr
    refine ⟨h.1, h.2.1, ?_⟩
    rw [hx, hx]
    simpa only [Category.assoc] using congrArg (· ≫ u) h.2.2
  choose map hb hu using @lift
  let F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck :=
    { obj := X
      map := fun f => map _ _ f
      map_id := by
        intro x
        apply markedMapTotalCurveMap_ext Q
        · rw [hb]; rfl
        · rw [hu, markedMapTotalCurveMap_id, markedMapTotalCurveMap_id]
          rfl
      map_comp := by
        intro x y z f g
        apply markedMapTotalCurveMap_ext Q
        · change _ = ((map _ _ f).base ≫ (map _ _ g).base).left
          rw [hb, hb, hb]
          rfl
        · rw [hu, markedMapTotalCurveMap_comp, markedMapTotalCurveMap_comp, hu, hu] }
  refine ⟨F, fun x => rfl, ?_, fun x => Iso.refl _, ?_, ?_⟩
  · intro x y f
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact hb x y f
  · intro x y f
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact hu x y f
  · intro x
    refine ⟨?_, fun a => ?_, ?_⟩
    · rw [Iso.refl_hom, Category.id_comp, eqToHom_refl, Over.id_left, Category.comp_id]
      rfl
    · rw [Iso.refl_hom, Category.comp_id, eqToHom_refl, Over.id_left, Category.id_comp]
      rfl
    · rw [Iso.refl_hom, Category.id_comp]
      exact hx x

/-- The induced transformation of relative stable map stacks identifies
the universal curves and commutes with the map to the target. -/
theorem stableMapStrongBaseChange {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀)
    (sq : IsPullback u p q b) (n : ℕ) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty q n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∃ α : sliceExtension A ⟶ sliceExtension D,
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
  intro P Q A D
  obtain ⟨F, hb, hn, e, he, hk⟩ := stableMapTotalBaseChange p b q u sq n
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
  obtain ⟨α, c, hc, _⟩ := sliceExtensionStrongOfTotalMarked hD (X ⋙ F) t
  let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
  let r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b :=
    Functor.isoWhiskerRight c (CoGrothendieck.forget D) ≪≫ Functor.isoWhiskerLeft X m
  refine ⟨α, r, ?_, ?_⟩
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
