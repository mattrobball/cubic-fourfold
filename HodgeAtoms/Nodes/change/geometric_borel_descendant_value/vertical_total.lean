module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Forget the projection parameter of a relative stable map. The resulting
absolute family retains the same curve, and any arrow of absolute families
preserves the parameter, as can be read off at one marking. -/
theorem verticalMarkedMapTotalFunctor {S B Y : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) (i : Fin n) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty (p ≫ b) n
    ∃ F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck,
      F.Full ∧ F.Faithful ∧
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
        (F.obj x).fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) (F.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom := by
  intro P Q
  let j (x : P.fullsubcategory.CoGrothendieck) :
      pullback p x.base.hom ⟶ pullback (p ≫ b) (x.base.hom ≫ b) :=
    pullback.lift (pullback.fst p x.base.hom) (pullback.snd p x.base.hom)
      (by rw [← Category.assoc, pullback.condition, Category.assoc])
  have hj (x) := show j x ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _
  have hmono (x) : Mono (j x) := by
    constructor
    intro T a c h
    have e : j x ≫ pullback.fst _ _ = pullback.fst p x.base.hom := pullback.lift_fst _ _ _
    apply pullback.hom_ext
    · rw [← e, ← Category.assoc, h, Category.assoc]
    · rw [← hj x, ← Category.assoc, h, Category.assoc]
  let X (x : P.fullsubcategory.CoGrothendieck) : Q.fullsubcategory.CoGrothendieck :=
    ⟨(Over.map b).obj x.base, ⟨⟨⟨x.fiber.obj.of.obj.postcomp (j x) (hj x), x.fiber.obj.of.property⟩⟩,
      (PrestableMap.isStableMap_postcomp_iff _ (j x) (hj x)).mpr x.fiber.property⟩⟩
  have hx (x) : (X x).fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) (X x).base.hom =
      x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom := by
    change (x.fiber.obj.of.obj.map ≫ j x) ≫ pullback.fst (p ≫ b) (x.base.hom ≫ b) = _
    rw [Category.assoc, show j x ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _]
  have lift (x y : P.fullsubcategory.CoGrothendieck) (f : x ⟶ y) : ∃ g : X x ⟶ X y, g.base = (Over.map b).map f.base ∧
      markedMapTotalCurveMap Q g = markedMapTotalCurveMap P f := by
    have h := (exists_markedMapTotalCurveMap_iff P f.base (markedMapTotalCurveMap P f)).mp
      ⟨f, rfl, rfl⟩
    apply (exists_markedMapTotalCurveMap_iff Q _ _).mpr
    refine ⟨h.1, h.2.1, ?_⟩
    rw [hx, hx]
    exact h.2.2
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
  have faithful : F.Faithful := by
    constructor
    intro x y f g h
    change map _ _ f = map _ _ g at h
    apply markedMapTotalCurveMap_ext P
    · have t := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
      rw [hb, hb] at t
      have tx27 := congrArg (fun a => Over.Hom.left a) t
      exact tx27
    · exact (hu _ _ f).symm.trans ((congrArg (markedMapTotalCurveMap Q) h).trans (hu _ _ g))
  have full : F.Full := by
    constructor
    intro x y g
    change X x ⟶ X y at g
    let u := markedMapTotalCurveMap Q g
    have h := (exists_markedMapTotalCurveMap_iff Q g.base u).mp ⟨g, rfl, rfl⟩
    have ht := h.2.2
    rw [hx, hx] at ht
    have hp (z : P.fullsubcategory.CoGrothendieck) :
        z.fiber.obj.of.obj.map ≫ pullback.fst p z.base.hom ≫ p =
          z.fiber.obj.of.obj.curve.toBase ≫ z.base.hom := by
      rw [pullback.condition, ← Category.assoc, z.fiber.obj.of.obj.w]
    have hy : g.base.left ≫ y.base.hom = x.base.hom := by
      have t := congrArg (fun l => l ≫ p) ht
      dsimp only at t
      rw [Category.assoc, Category.assoc, Category.assoc, hp, hp] at t
      have w : u ≫ y.fiber.obj.of.obj.curve.toBase =
          x.fiber.obj.of.obj.curve.toBase ≫ g.base.left := h.1.w
      rw [← Category.assoc, w, Category.assoc] at t
      have m := congrArg (fun l => x.fiber.obj.of.obj.curve.marking i ≫ l) t
      simpa only [← Category.assoc, x.fiber.obj.of.obj.curve.marking_comp_toBase,
        Category.id_comp] using m
    obtain ⟨f, hf, he⟩ := (exists_markedMapTotalCurveMap_iff P
      (Over.homMk g.base.left hy : x.base ⟶ y.base) u).mpr ⟨h.1, h.2.1, ht⟩
    refine ⟨f, markedMapTotalCurveMap_ext Q _ _ ?_ ?_⟩
    · change (map _ _ f).base.left = _
      rw [hb, hf]
      rfl
    · exact (hu _ _ f).trans he

  refine ⟨F, full, faithful, fun x => rfl, ?_, fun x => Iso.refl _, ?_, ?_⟩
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

end HodgeAtoms.Stack
