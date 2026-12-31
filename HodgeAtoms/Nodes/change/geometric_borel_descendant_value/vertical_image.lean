module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stack

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Every stable map whose composition with the projection comes from the test
scheme belongs to the fibrewise essential image of the vertical inclusion. -/
theorem verticalStableMapEssentialImage {S B Y : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty (p ≫ b) n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∀ α : sliceExtension A ⟶ sliceExtension D,
      let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∀ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) →
      ∀ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom) →
      ∀ (U : Scheme.{0}) (z : (sliceExtension D).obj ⟨op U⟩),
        let ξ := z.val.fiber.obj.of.obj
        ∀ y : z.val.base.left ⟶ B, y ≫ b = z.val.base.hom →
          ξ.map ≫ pullback.fst (p ≫ b) z.val.base.hom ≫ p = ξ.curve.toBase ≫ y →
          (α.app ⟨op U⟩).toFunctor.essImage z := by
  intro P Q A D α X Z r hr e hk U z ξ y hy hproj
  let u := z.val.base.hom
  let j : pullback p y ⟶ pullback (p ≫ b) u :=
    pullback.lift (pullback.fst p y) (pullback.snd p y)
      (by rw [← Category.assoc, pullback.condition, Category.assoc, hy])
  have hj₁ : j ≫ pullback.fst _ _ = pullback.fst p y := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd _ _ = pullback.snd p y := pullback.lift_snd _ _ _
  have : Mono j := by
    constructor
    intro T a c e
    apply pullback.hom_ext
    · rw [← hj₁, ← Category.assoc, e, Category.assoc]
    · rw [← hj₂, ← Category.assoc, e, Category.assoc]
  have hstable : ξ.IsStableMap := z.val.fiber.property
  let η : PrestableMap (pullback.snd p y) n :=
    ⟨ξ.curve, pullback.lift (ξ.map ≫ pullback.fst _ _) ξ.curve.toBase
      ((Category.assoc _ _ _).trans hproj), pullback.lift_snd _ _ _⟩
  have he : η.postcomp j hj₂ = ξ := by
    have hm : η.map ≫ j = ξ.map := by
      apply pullback.hom_ext
      · rw [Category.assoc, hj₁]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, hj₂, η.w, ξ.w]
    exact congrArg (fun m : {m : ξ.curve.total ⟶ pullback (p ≫ b) u //
        m ≫ pullback.snd _ _ = ξ.curve.toBase} =>
      (⟨ξ.curve, m.val, m.property⟩ : PrestableMap (pullback.snd (p ≫ b) u) n))
      (show (⟨η.map ≫ j, (η.postcomp j hj₂).w⟩ : {m : ξ.curve.total ⟶ pullback (p ≫ b) u //
        m ≫ pullback.snd _ _ = ξ.curve.toBase}) = ⟨ξ.map, ξ.w⟩ from Subtype.ext hm)
  have hs : η.IsStableMap := (η.isStableMap_postcomp_iff j hj₂).mp (he.symm ▸ hstable)
  let x : (sliceExtension A).obj ⟨op U⟩ :=
    ⟨⟨Over.mk y, ⟨⟨⟨η, z.val.fiber.obj.of.property⟩⟩, hs⟩⟩, z.property⟩
  let a : (sliceExtension A).CoGrothendieck := ⟨U, x⟩
  let w := (α.app ⟨op U⟩).toFunctor.obj x
  let m : w.val.base ⟶ z.val.base :=
    r.hom.app a ≫ Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact hy.symm)
  have hm : m.left = (r.hom.app a).left := Category.comp_id _
  obtain ⟨h₁,h₂,h₃⟩ := hk a
  have hh : IsIso (r.hom.app a).left := (Over.forget S).map_isIso _
  have : IsIso m.left := hm.symm ▸ hh
  obtain ⟨g,hg,_⟩ := (exists_markedMapTotalCurveMap_iff Q (x := w.val) (y := z.val)
    m (e a).hom).mpr (by
      refine ⟨IsPullback.of_horiz_isIso ⟨?_⟩, ?_, ?_⟩
      · rw [hm]
        exact h₁
      · intro l
        rw [hm]
        exact h₂ l
      · have eq : η.map ≫ pullback.fst p y = ξ.map ≫ pullback.fst (p ≫ b) u :=
          pullback.lift_fst _ _ _
        rw [show z.val.fiber.obj.of.obj.map ≫ pullback.fst _ _ = _ from eq.symm]
        exact h₃.symm)
  have hg' : (totalProj D).IsHomLift (𝟙 U) g := by
    apply IsHomLift.of_commsq _ _ _ w.property z.property
    change g.base.left ≫ _ = _
    rw [hg, hm, Category.comp_id]
    exact hr a
  have hgpd : IsGroupoid ((sliceExtension D).obj ⟨op U⟩) := by
    apply sliceExtension_isGroupoid
    intro T
    constructor
    intro X Y f
    exact (ObjectProperty.isoMk (Q.prop ⟨T⟩) (X := X) (Y := Y) (Core.isoMk f.hom.iso)).isIso_hom
  exact ⟨x, ⟨asIso (⟨g, hg'⟩ : w ⟶ z)⟩⟩

end HodgeAtoms.Stack
