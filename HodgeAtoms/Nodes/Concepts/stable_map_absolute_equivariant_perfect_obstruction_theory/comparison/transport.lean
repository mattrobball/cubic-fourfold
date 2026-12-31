module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api

public section
open CategoryTheory Limits AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {B V B' V' : Scheme.{0}} {s : V ⟶ B} {s' : V' ⟶ B'} {n : ℕ}
    (P : (markedMapSlicePseudofunctor s n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor s' n).ObjectProperty) [Q.IsClosedUnderMapObj]

/-- An isomorphism in the total category induces an isomorphism of source curves. -/
theorem markedCurveIsoOfTotal {x y : P.fullsubcategory.CoGrothendieck} (i : x ≅ y) :
    ∃ k : x.fiber.obj.of.obj.curve.total ≅ y.fiber.obj.of.obj.curve.total,
      k.hom = markedMapTotalCurveMap P i.hom ∧ k.inv = markedMapTotalCurveMap P i.inv := by
  refine ⟨⟨markedMapTotalCurveMap P i.hom, markedMapTotalCurveMap P i.inv, ?_, ?_⟩, rfl, rfl⟩
  · rw [← markedMapTotalCurveMap_comp, i.hom_inv_id, markedMapTotalCurveMap_id]
  · rw [← markedMapTotalCurveMap_comp, i.inv_hom_id, markedMapTotalCurveMap_id]

local notation "π₁" => markedMapTotalCurveMap P
local notation "π₂" => markedMapTotalCurveMap Q

/-- Transport a natural comparison of pointed curves, together with
its lifted evaluation, through changes of representatives on both sides. -/
theorem mixedCurveTransport {C : Type 1} [Category.{0} C]
    (Y : C ⥤ P.fullsubcategory.CoGrothendieck) (X : C ⥤ Q.fullsubcategory.CoGrothendieck)
    (Y' : C → P.fullsubcategory.CoGrothendieck) (X' : C → Q.fullsubcategory.CoGrothendieck)
    (b : ∀ x, Y.obj x ≅ Y' x) (a : ∀ x, X.obj x ≅ X' x)
    (k : ∀ x, (Y' x).fiber.obj.of.obj.curve.total ≅ (X' x).fiber.obj.of.obj.curve.total)
    (hn : ∀ {x y} (f : x ⟶ y),
      π₁ ((b x).inv ≫ Y.map f ≫ (b y).hom) ≫ (k y).hom =
        (k x).hom ≫ π₂ ((a x).inv ≫ X.map f ≫ (a y).hom))
    (d : ∀ x, (Y.obj x).base.left ⟶ (X.obj x).base.left)
    (d' : ∀ x, (Y' x).base.left ⟶ (X' x).base.left)
    (hd : ∀ x, (b x).hom.base.left ≫ d' x = d x ≫ (a x).hom.base.left)
    {U Z : Scheme.{0}} (p : Z ⟶ U) (q : Z ⟶ V') (t : Z ⟶ V)
    (u : ∀ x, (X.obj x).base.left ⟶ U)
    (u' : ∀ x, (X' x).base.left ⟶ U)
    (hu : ∀ x, (a x).hom.base.left ≫ u' x = u x)
    (hk : ∀ x,
      let ξ := (X' x).fiber.obj.of.obj
      let ζ := (Y' x).fiber.obj.of.obj
      (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d' x ∧
      (∀ i, ζ.curve.marking i ≫ (k x).hom = d' x ≫ ξ.curve.marking i) ∧
      ∃ j : ξ.curve.total ⟶ Z,
        j ≫ p = ξ.curve.toBase ≫ u' x ∧
        j ≫ q = ξ.map ≫ pullback.fst s' (X' x).base.hom ∧
        ζ.map ≫ pullback.fst s (Y' x).base.hom = (k x).hom ≫ j ≫ t) :
    ∃ κ : ∀ x, (Y.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      MarkedMapTotalCurveNatural P Q Y X κ ∧ ∀ x,
      let ξ := (X.obj x).fiber.obj.of.obj
      let ζ := (Y.obj x).fiber.obj.of.obj
      (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d x ∧
      (∀ i, ζ.curve.marking i ≫ (κ x).hom = d x ≫ ξ.curve.marking i) ∧
      ∃ j : ξ.curve.total ⟶ Z,
        j ≫ p = ξ.curve.toBase ≫ u x ∧
        j ≫ q = ξ.map ≫ pullback.fst s' (X.obj x).base.hom ∧
        ζ.map ≫ pullback.fst s (Y.obj x).base.hom = (κ x).hom ≫ j ≫ t := by
  choose l lh li using fun x => markedCurveIsoOfTotal P (b x)
  choose r rh ri using fun x => markedCurveIsoOfTotal Q (a x)
  let κ (x : C) := l x ≪≫ k x ≪≫ (r x).symm
  have w (x) : (κ x).hom ≫ (r x).hom = (l x).hom ≫ (k x).hom := by simp [κ]
  refine ⟨κ, (markedMapTotalCurveNatural_iff P Q Y X κ).mpr ?_, ?_⟩
  · intro x y f
    have h := hn f
    simp only [markedMapTotalCurveMap_comp, ← lh, ← li, ← rh, ← ri, Category.assoc] at h
    apply (cancel_epi (l x).inv).mp
    apply (cancel_mono (r y).hom).mp
    simpa [κ, Category.assoc] using h
  intro x
  obtain ⟨ht, hm, j, hj, hx, hy⟩ := hk x
  obtain ⟨ha, ma, ea⟩ := markedMapTotalCurveMap_comm Q (a x).hom
  obtain ⟨hb, mb, eb⟩ := markedMapTotalCurveMap_comm P (b x).hom
  rw [← rh] at ha ma ea
  rw [← lh] at hb mb eb
  refine ⟨?_, ?_, (r x).hom ≫ j, ?_, ?_, ?_⟩
  · have : IsIso (a x).hom.base.left :=
      ⟨⟨(a x).inv.base.left, congrArg (fun f => f.base.left) (a x).hom_inv_id,
        congrArg (fun f => f.base.left) (a x).inv_hom_id⟩⟩
    apply (cancel_mono (a x).hom.base.left).mp
    rw [Category.assoc, ← ha, ← Category.assoc, w, Category.assoc, ht,
      ← Category.assoc, hb, Category.assoc, hd, Category.assoc]
  · intro i
    apply (cancel_mono (r x).hom).mp
    rw [Category.assoc, w, ← Category.assoc, mb, Category.assoc, hm, ← Category.assoc,
      hd, Category.assoc, Category.assoc, ma]
  · rw [Category.assoc, hj, ← Category.assoc, ha, Category.assoc, hu]
  · rw [Category.assoc, hx, ea]
  · rw [← eb, hy, Category.assoc, ← Category.assoc (κ x).hom, w, Category.assoc]

end HodgeAtoms
