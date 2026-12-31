module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open SemiCartesianMonoidalCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S B : Scheme.{0}} (U X : Over S) (Y : Over B)
    (cover : (U ⊗ X).left ⟶ Y.left) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]

/-- Transfer the source curve comparison along the associated bundle chart. -/
theorem associatedCurveIso_lift {V : Scheme.{0}} (u : V ⟶ U.left)
    {x x' : P.fullsubcategory.CoGrothendieck} {y y' : Q.fullsubcategory.CoGrothendieck}
    (hx : x.base.left = V) (hx' : x'.base.left = V)
    (hy : y.base.left = V) (hy' : y'.base.left = V) (h : y.base = y'.base)
    (i : x ≅ x') (hi : i.hom.base.left = eqToHom (hx.trans hx'.symm))
    (k : y.fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total)
    (k' : y'.fiber.obj.of.obj.curve.total ≅ x'.fiber.obj.of.obj.curve.total)
    (hk : k.hom ≫ x.fiber.obj.of.obj.curve.toBase =
      y.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy.trans hx.symm))
    (hk' : k'.hom ≫ x'.fiber.obj.of.obj.curve.toBase =
      y'.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy'.trans hx'.symm))
    (hm : ∀ a, y.fiber.obj.of.obj.curve.marking a ≫ k.hom =
      eqToHom (hy.trans hx.symm) ≫ x.fiber.obj.of.obj.curve.marking a)
    (hm' : ∀ a, y'.fiber.obj.of.obj.curve.marking a ≫ k'.hom =
      eqToHom (hy'.trans hx'.symm) ≫ x'.fiber.obj.of.obj.curve.marking a)
    (j : x.fiber.obj.of.obj.curve.total ⟶ (U ⊗ X).left)
    (j' : x'.fiber.obj.of.obj.curve.total ⟶ (U ⊗ X).left)
    (ju : j ≫ (fst U X).left = x.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx ≫ u)
    (ju' : j' ≫ (fst U X).left = x'.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx' ≫ u)
    (jx : j ≫ (snd U X).left = x.fiber.obj.of.obj.map ≫ pullback.fst X.hom x.base.hom)
    (jx' : j' ≫ (snd U X).left = x'.fiber.obj.of.obj.map ≫ pullback.fst X.hom x'.base.hom)
    (jy : y.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y.base.hom = k.hom ≫ j ≫ cover)
    (jy' : y'.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y'.base.hom = k'.hom ≫ j' ≫ cover) :
    ∃ l : y ≅ y', l.hom.base = eqToHom h ∧
      markedMapTotalCurveMap Q l.hom ≫ k'.hom = k.hom ≫ markedMapTotalCurveMap P i.hom := by
  let c : x.fiber.obj.of.obj.curve.total ≅ x'.fiber.obj.of.obj.curve.total :=
    ⟨markedMapTotalCurveMap P i.hom, markedMapTotalCurveMap P i.inv,
      by rw [← markedMapTotalCurveMap_comp, i.hom_inv_id, markedMapTotalCurveMap_id],
      by rw [← markedMapTotalCurveMap_comp, i.inv_hom_id, markedMapTotalCurveMap_id]⟩
  obtain ⟨hπ, hmark, hmap⟩ := markedMapTotalCurveMap_comm P i.hom
  have hj : c.hom ≫ j' = j := by
    apply (isPullback_overTensor U X).hom_ext
    · change (markedMapTotalCurveMap P i.hom ≫ j') ≫ (fst U X).left = _
      rw [Category.assoc, ju', ← Category.assoc, hπ, hi, ju, Category.assoc, eqToHom_trans_assoc]
    · rw [Category.assoc, jx', jx]
      exact hmap
  let a := k ≪≫ c ≪≫ k'.symm
  have ha : a.hom ≫ k'.hom = k.hom ≫ markedMapTotalCurveMap P i.hom := by
    change (k.hom ≫ c.hom ≫ k'.inv) ≫ k'.hom = _
    rw [Category.assoc, Category.assoc, k'.inv_hom_id, Category.comp_id]
  have hbase : a.hom ≫ y'.fiber.obj.of.obj.curve.toBase =
      y.fiber.obj.of.obj.curve.toBase ≫ (eqToHom h).left := by
    apply (cancel_mono (eqToHom (hy'.trans hx'.symm))).mp
    rw [Category.assoc, ← hk', ← Category.assoc, ha, Category.assoc, hπ, ← Category.assoc,
      hk, hi, Over.eqToHom_left, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
  have hmarks (t) : y.fiber.obj.of.obj.curve.marking t ≫ a.hom =
      (eqToHom h).left ≫ y'.fiber.obj.of.obj.curve.marking t := by
    apply (cancel_mono k'.hom).mp
    rw [Category.assoc, ha, ← Category.assoc, hm, Category.assoc, hmark, hi,
      Category.assoc, hm', Over.eqToHom_left, eqToHom_trans_assoc, eqToHom_trans_assoc]
  have hmaps : a.hom ≫ y'.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y'.base.hom =
      y.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y.base.hom := by
    rw [jy', ← Category.assoc, ha, jy, Category.assoc, ← Category.assoc (markedMapTotalCurveMap P i.hom)]
    exact congrArg (fun m => k.hom ≫ m ≫ cover) hj
  obtain ⟨l, hl, hc⟩ := markedMapTotalCurveMap_lift Q h a hbase hmarks hmaps
  exact ⟨l, hl, by rw [hc, ha]⟩

/-- A comparison of the original maps determines a natural comparison
on the associated bundle when the chart parameter is common. -/
theorem associatedCurveIso_natural {C : Type*} [Category* C]
    (F F' : C ⥤ P.fullsubcategory.CoGrothendieck)
    (G G' : C ⥤ Q.fullsubcategory.CoGrothendieck)
    (V : C → Scheme.{0}) (u : ∀ x, V x ⟶ U.left)
    (hx : ∀ x, (F.obj x).base.left = V x) (hx' : ∀ x, (F'.obj x).base.left = V x)
    (hy : ∀ x, (G.obj x).base.left = V x) (hy' : ∀ x, (G'.obj x).base.left = V x)
    (h : ∀ x, (G.obj x).base = (G'.obj x).base)
    (hn : ∀ {x y} (m : x ⟶ y),
      (G.map m).base ≫ eqToHom (h y) = eqToHom (h x) ≫ (G'.map m).base)
    (i : F ≅ F') (hi : ∀ x, (i.hom.app x).base.left = eqToHom ((hx x).trans (hx' x).symm))
    (k : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (F.obj x).fiber.obj.of.obj.curve.total)
    (k' : ∀ x, (G'.obj x).fiber.obj.of.obj.curve.total ≅ (F'.obj x).fiber.obj.of.obj.curve.total)
    (nk : ∀ {x y} (m : x ⟶ y), markedMapTotalCurveMap Q (G.map m) ≫ (k y).hom =
      (k x).hom ≫ markedMapTotalCurveMap P (F.map m))
    (nk' : ∀ {x y} (m : x ⟶ y), markedMapTotalCurveMap Q (G'.map m) ≫ (k' y).hom =
      (k' x).hom ≫ markedMapTotalCurveMap P (F'.map m))

    (chart : ∀ x,
      let ξ := (F.obj x).fiber.obj.of.obj
      let ζ := (G.obj x).fiber.obj.of.obj
      (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
      (∀ a, ζ.curve.marking a ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking a) ∧
      ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
        j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
        j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F.obj x).base.hom ∧
        ζ.map ≫ pullback.fst Y.hom (G.obj x).base.hom = (k x).hom ≫ j ≫ cover)
    (chart' : ∀ x,
      let ξ := (F'.obj x).fiber.obj.of.obj
      let ζ := (G'.obj x).fiber.obj.of.obj
      (k' x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy' x).trans (hx' x).symm) ∧
      (∀ a, ζ.curve.marking a ≫ (k' x).hom = eqToHom ((hy' x).trans (hx' x).symm) ≫ ξ.curve.marking a) ∧
      ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
        j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx' x) ≫ u x ∧
        j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F'.obj x).base.hom ∧
        ζ.map ≫ pullback.fst Y.hom (G'.obj x).base.hom = (k' x).hom ≫ j ≫ cover) :
    ∃ l : G ≅ G', ∀ x, (l.hom.app x).base = eqToHom (h x) := by
  have ex (x : C) : ∃ l : G.obj x ≅ G'.obj x, l.hom.base = eqToHom (h x) ∧
      markedMapTotalCurveMap Q l.hom ≫ (k' x).hom =
        (k x).hom ≫ markedMapTotalCurveMap P (i.hom.app x) := by
    obtain ⟨hk, hm, j, ju, jx, jy⟩ := chart x
    obtain ⟨hk', hm', j', ju', jx', jy'⟩ := chart' x
    exact associatedCurveIso_lift U X Y cover P Q (u x) (hx x) (hx' x) (hy x) (hy' x)
      (h x) (i.app x) (hi x) (k x) (k' x) hk hk' hm hm' j j' ju ju' jx jx' jy jy'
  choose l hl hc using ex
  refine ⟨NatIso.ofComponents l ?_, hl⟩
  intro x y m
  apply markedMapTotalCurveMap_ext Q
  · change ((G.map m).base ≫ (l y).hom.base).left = ((l x).hom.base ≫ (G'.map m).base).left
    rw [hl, hl, hn]
  · apply (cancel_mono (k' y).hom).mp
    rw [markedMapTotalCurveMap_comp, markedMapTotalCurveMap_comp, Category.assoc, hc,
      ← Category.assoc, nk, Category.assoc, ← markedMapTotalCurveMap_comp, i.hom.naturality,
      markedMapTotalCurveMap_comp, Category.assoc (markedMapTotalCurveMap Q (l x).hom),
      nk', ← Category.assoc (markedMapTotalCurveMap Q (l x).hom), hc, Category.assoc]

end HodgeAtoms
