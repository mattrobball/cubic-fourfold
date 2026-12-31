module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.marked_map_iso

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.MarkedMapPrestack
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    {x y z : P.fullsubcategory.CoGrothendieck}

theorem markedMapTotalCurveMap_comp (f : x ⟶ y) (g : y ⟶ z) :
    markedMapTotalCurveMap P (f ≫ g) =
      markedMapTotalCurveMap P f ≫ markedMapTotalCurveMap P g := by
  unfold markedMapTotalCurveMap
  change (f.fiber.hom ≫ (markedMapPull sY n f.base).map g.fiber.hom ≫
    (markedMapPullComp sY n g.base f.base).inv.app z.fiber.obj).iso.hom.hom.curve.hom ≫
      pullback.fst z.fiber.obj.of.obj.curve.toBase (f.base.left ≫ g.base.left) = _
  rw [crv_comp, crv_comp, pullComp_inv_curve, pull_map_curve]
  erw [Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
    ← Category.assoc (pullback.map ..), pullback.lift_fst]
  simp only [Category.assoc]
  rfl

theorem markedMapTotalCurveMap_id (x : P.fullsubcategory.CoGrothendieck) :
    markedMapTotalCurveMap P (𝟙 x) = 𝟙 _ := by
  have hi : IsIso (markedMapTotalCurveMap P (𝟙 x)) := by
    let h : x ⟶ x := 𝟙 x
    let f := h.fiber.hom
    have : IsIso f.iso.hom.hom.curve.hom :=
      ⟨⟨f.iso.inv.hom.curve.hom, curve_hom_inv f, curve_inv_hom f⟩⟩
    change IsIso (f.iso.hom.hom.curve.hom ≫ pullback.fst x.fiber.obj.of.obj.curve.toBase
      (𝟙 x.base.left))
    infer_instance
  apply (cancel_epi (markedMapTotalCurveMap P (𝟙 x))).mp
  rw [← markedMapTotalCurveMap_comp, Category.id_comp, Category.comp_id]

theorem markedMapTotalCurveMap_ext (f g : x ⟶ y) (hb : f.base.left = g.base.left)
    (hc : markedMapTotalCurveMap P f = markedMapTotalCurveMap P g) : f = g := by
  rcases f with ⟨a, f⟩
  rcases g with ⟨b, g⟩
  have h : a = b := Over.OverMorphism.ext hb
  subst b
  have eq : f = g := by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    apply (IsPullback.of_hasPullback y.fiber.obj.of.obj.curve.toBase a.left).hom_ext
    · exact hc
    · exact f.hom.iso.hom.hom.curve.hom_comp_toBase.trans
        g.hom.iso.hom.hom.curve.hom_comp_toBase.symm
  cases eq
  rfl

theorem markedMapTotalCurveMap_lift (h : x.base = y.base)
    (e : x.fiber.obj.of.obj.curve.total ≅ y.fiber.obj.of.obj.curve.total)
    (hπ : e.hom ≫ y.fiber.obj.of.obj.curve.toBase =
      x.fiber.obj.of.obj.curve.toBase ≫ (eqToHom h).left)
    (hm : ∀ i, x.fiber.obj.of.obj.curve.marking i ≫ e.hom =
      (eqToHom h).left ≫ y.fiber.obj.of.obj.curve.marking i)
    (hf : e.hom ≫ y.fiber.obj.of.obj.map ≫ pullback.fst sY y.base.hom =
      x.fiber.obj.of.obj.map ≫ pullback.fst sY x.base.hom) :
    ∃ i : x ≅ y, i.hom.base = eqToHom h ∧ markedMapTotalCurveMap P i.hom = e.hom := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  change a = b at h
  subst b
  have hπ' : e.hom ≫ y.obj.of.obj.curve.toBase = x.obj.of.obj.curve.toBase :=
    hπ.trans (Category.comp_id _)
  have hm' (i) : x.obj.of.obj.curve.marking i ≫ e.hom = y.obj.of.obj.curve.marking i :=
    (hm i).trans (Category.id_comp _)
  obtain ⟨i, hi⟩ := markedMapIso_of_totalIso x.obj y.obj e hπ' hm' hf
  let j : x ≅ y := ObjectProperty.isoMk _ i
  refine ⟨(ι P.fullsubcategory a).mapIso j, rfl, ?_⟩
  have hj : j.hom.hom = i.hom := rfl
  have hcurvej : j.hom.hom.iso.hom.hom.curve.hom = e.hom := by rw [hj]; exact hi
  change markedMapTotalCurveMap P ((ι P.fullsubcategory a).map j.hom) = e.hom
  unfold markedMapTotalCurveMap
  have hfib : ((ι P.fullsubcategory a).map j.hom).fiber =
      j.hom ≫ (P.fullsubcategory.mapId ⟨op a⟩).inv.toNatTrans.app y := rfl
  rw [hfib]
  change ((j.hom ≫ (P.fullsubcategory.mapId ⟨op a⟩).inv.toNatTrans.app y).hom).iso.hom.hom.curve.hom ≫
    pullback.fst y.obj.of.obj.curve.toBase (𝟙 a.left) = e.hom
  have hid' := markedMapTotalCurveMap_id P (⟨a, y⟩ : P.fullsubcategory.CoGrothendieck)
  unfold markedMapTotalCurveMap at hid'
  change ((P.fullsubcategory.mapId ⟨op a⟩).inv.toNatTrans.app y).hom.iso.hom.hom.curve.hom ≫
    pullback.fst y.obj.of.obj.curve.toBase (𝟙 a.left) = 𝟙 y.obj.of.obj.curve.total at hid'
  rw [show ((j.hom ≫ (P.fullsubcategory.mapId ⟨op a⟩).inv.toNatTrans.app y).hom).iso.hom.hom.curve.hom =
      j.hom.hom.iso.hom.hom.curve.hom ≫
        ((P.fullsubcategory.mapId ⟨op a⟩).inv.toNatTrans.app y).hom.iso.hom.hom.curve.hom from
    crv_comp (j.hom.hom) ((P.fullsubcategory.mapId ⟨op a⟩).inv.toNatTrans.app y).hom]
  rw [Category.assoc, hid', Category.comp_id, hcurvej]

theorem markedMapTotalCurveMap_comm (f : x ⟶ y) :
    (markedMapTotalCurveMap P f ≫ y.fiber.obj.of.obj.curve.toBase =
      x.fiber.obj.of.obj.curve.toBase ≫ f.base.left) ∧
    (∀ i, x.fiber.obj.of.obj.curve.marking i ≫ markedMapTotalCurveMap P f =
      f.base.left ≫ y.fiber.obj.of.obj.curve.marking i) ∧
    markedMapTotalCurveMap P f ≫ y.fiber.obj.of.obj.map ≫ pullback.fst sY y.base.hom =
      x.fiber.obj.of.obj.map ≫ pullback.fst sY x.base.hom := by
  let φ := f.fiber.hom.iso.hom.hom
  let a := f.base
  let X := y.fiber.obj
  unfold markedMapTotalCurveMap
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ a.left) φ.curve.hom_comp_toBase
  · rw [← Category.assoc, φ.curve.marking_comp_hom]
    change pullback.lift (a.left ≫ X.of.obj.curve.marking i) (𝟙 _) _ ≫
      pullback.fst X.of.obj.curve.toBase a.left = _
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, ← pull_map_fst a X, ← Category.assoc]
    exact congrArg (· ≫ pullback.fst sY x.base.hom) φ.hom_comp_map


/-- Over an arbitrary change of test scheme, a total-space map comes from
a morphism of marked maps precisely when it is cartesian and respects the
sections and the target. -/
theorem exists_markedMapTotalCurveMap_iff (a : x.base ⟶ y.base)
    (u : x.fiber.obj.of.obj.curve.total ⟶ y.fiber.obj.of.obj.curve.total) :
    (∃ f : x ⟶ y, f.base = a ∧ markedMapTotalCurveMap P f = u) ↔
      IsPullback u x.fiber.obj.of.obj.curve.toBase y.fiber.obj.of.obj.curve.toBase a.left ∧
      (∀ i, x.fiber.obj.of.obj.curve.marking i ≫ u =
        a.left ≫ y.fiber.obj.of.obj.curve.marking i) ∧
      u ≫ y.fiber.obj.of.obj.map ≫ pullback.fst sY y.base.hom =
        x.fiber.obj.of.obj.map ≫ pullback.fst sY x.base.hom := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    refine ⟨?_, (markedMapTotalCurveMap_comm P f).2⟩
    let m := f.fiber.hom
    have : IsIso m.iso.hom.hom.curve.hom :=
      ⟨⟨m.iso.inv.hom.curve.hom, curve_hom_inv m, curve_inv_hom m⟩⟩
    refine (IsPullback.of_hasPullback y.fiber.obj.of.obj.curve.toBase f.base.left).of_iso'
      (asIso m.iso.hom.hom.curve.hom) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id]
      rfl
    · rw [Iso.refl_hom, Category.comp_id]
      exact m.iso.hom.hom.curve.hom_comp_toBase
  · rintro ⟨h, hm, ht⟩
    let Y' := (markedMapPull sY n a).obj y.fiber.obj
    have hπ : h.isoPullback.hom ≫ Y'.of.obj.curve.toBase =
        x.fiber.obj.of.obj.curve.toBase := h.isoPullback_hom_snd
    have hs (i) : x.fiber.obj.of.obj.curve.marking i ≫ h.isoPullback.hom =
        Y'.of.obj.curve.marking i := by
      change _ = pullback.lift (a.left ≫ y.fiber.obj.of.obj.curve.marking i) (𝟙 _) _
      apply pullback.hom_ext
      · rw [Category.assoc, h.isoPullback_hom_fst, pullback.lift_fst, hm]
      · rw [Category.assoc, h.isoPullback_hom_snd, pullback.lift_snd]
        exact x.fiber.obj.of.obj.curve.marking_comp_toBase i
    have ht' : h.isoPullback.hom ≫ Y'.of.obj.map ≫ pullback.fst sY x.base.hom =
        x.fiber.obj.of.obj.map ≫ pullback.fst sY x.base.hom := by
      unfold Y'
      rw [pull_map_fst, ← Category.assoc, h.isoPullback_hom_fst, ht]
    obtain ⟨i, hi⟩ := markedMapIso_of_totalIso x.fiber.obj Y' h.isoPullback hπ hs ht'
    let f : x ⟶ y := ⟨a, ObjectProperty.homMk i.hom⟩
    refine ⟨f, rfl, ?_⟩
    change i.hom.iso.hom.hom.curve.hom ≫ pullback.fst _ a.left = _
    rw [hi]
    exact h.isoPullback_hom_fst

end HodgeAtoms
