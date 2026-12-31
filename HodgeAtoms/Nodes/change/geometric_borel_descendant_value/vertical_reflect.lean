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

/-- Reverse the associated-bundle comparison of source curves when the
comparison on the associated maps is known and the orbit map sits over a
pullback square. -/
@[blueprint "HodgeAtoms.associatedCurveIso_reflect"]
theorem associatedCurveIso_reflect {V : Scheme.{0}} (u : V ⟶ U.left)
    {x x' : P.fullsubcategory.CoGrothendieck} {y y' : Q.fullsubcategory.CoGrothendieck}
    (hx : x.base.left = V) (hx' : x'.base.left = V)
    (hy : y.base.left = V) (hy' : y'.base.left = V) (h : y.base = y'.base)
    (hbase : x.base = x'.base) (π : U.left ⟶ B)
    (hsq : IsPullback cover (fst U X).left Y.hom π)
    (l : y ≅ y') (hl : l.hom.base = eqToHom h)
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
    ∃ i : x ≅ x', i.hom.base = eqToHom hbase ∧
      markedMapTotalCurveMap Q l.hom ≫ k'.hom = k.hom ≫ markedMapTotalCurveMap P i.hom := by
  let c : y.fiber.obj.of.obj.curve.total ≅ y'.fiber.obj.of.obj.curve.total :=
    ⟨markedMapTotalCurveMap Q l.hom, markedMapTotalCurveMap Q l.inv,
      by rw [← markedMapTotalCurveMap_comp, l.hom_inv_id, markedMapTotalCurveMap_id],
      by rw [← markedMapTotalCurveMap_comp, l.inv_hom_id, markedMapTotalCurveMap_id]⟩
  obtain ⟨hπ, hmark, hmap⟩ := markedMapTotalCurveMap_comm Q l.hom
  have hl_left : l.hom.base.left = (eqToHom h).left := by rw [hl]
  let a : x.fiber.obj.of.obj.curve.total ≅ x'.fiber.obj.of.obj.curve.total :=
    k.symm ≪≫ c ≪≫ k'
  have ha_def : a.hom = k.inv ≫ c.hom ≫ k'.hom := rfl
  have ha : c.hom ≫ k'.hom = k.hom ≫ a.hom := by
    rw [ha_def, ← Category.assoc, k.hom_inv_id, Category.id_comp]
  have hx_base : x.fiber.obj.of.obj.curve.toBase =
      k.inv ≫ y.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy.trans hx.symm) := by
    rw [← Category.id_comp x.fiber.obj.of.obj.curve.toBase, ← k.inv_hom_id,
      Category.assoc, hk]
  have hx_k_inv (t) : x.fiber.obj.of.obj.curve.marking t ≫ k.inv =
      eqToHom (hx.trans hy.symm) ≫ y.fiber.obj.of.obj.curve.marking t := by
    apply (Iso.comp_inv_eq k).mpr
    rw [Category.assoc, hm t, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hx'_k'_inv (t) : x'.fiber.obj.of.obj.curve.marking t ≫ k'.inv =
      eqToHom (hx'.trans hy'.symm) ≫ y'.fiber.obj.of.obj.curve.marking t := by
    apply (Iso.comp_inv_eq k').mpr
    rw [Category.assoc, hm' t, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hproj : a.hom ≫ x'.fiber.obj.of.obj.curve.toBase =
      x.fiber.obj.of.obj.curve.toBase ≫ (eqToHom hbase).left := by
    apply (cancel_mono (eqToHom (hx'.trans hx.symm))).mp
    have lhs_eq : (a.hom ≫ x'.fiber.obj.of.obj.curve.toBase) ≫
          eqToHom (hx'.trans hx.symm) =
        k.inv ≫ y.fiber.obj.of.obj.curve.toBase ≫ (eqToHom h).left ≫
          eqToHom (hy'.trans hx'.symm) ≫ eqToHom (hx'.trans hx.symm) := by
      rw [Category.assoc, ha_def]
      simp only [Category.assoc]
      have step1 : k'.hom ≫ x'.fiber.obj.of.obj.curve.toBase ≫
            eqToHom (hx'.trans hx.symm) =
          y'.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy'.trans hx'.symm) ≫
            eqToHom (hx'.trans hx.symm) := by
        rw [← Category.assoc, hk', Category.assoc]
      rw [step1]
      have step2 : c.hom ≫ y'.fiber.obj.of.obj.curve.toBase ≫
            eqToHom (hy'.trans hx'.symm) ≫ eqToHom (hx'.trans hx.symm) =
          y.fiber.obj.of.obj.curve.toBase ≫ l.hom.base.left ≫
            eqToHom (hy'.trans hx'.symm) ≫ eqToHom (hx'.trans hx.symm) := by
        rw [← Category.assoc, hπ, Category.assoc]
      rw [step2, hl_left]
    have rhs_eq : (x.fiber.obj.of.obj.curve.toBase ≫ (eqToHom hbase).left) ≫
          eqToHom (hx'.trans hx.symm) =
        k.inv ≫ y.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy.trans hx.symm) ≫
          (eqToHom hbase).left ≫ eqToHom (hx'.trans hx.symm) := by
      rw [Category.assoc, hx_base]
      simp only [Category.assoc]
    rw [lhs_eq, rhs_eq, Over.eqToHom_left h, Over.eqToHom_left hbase]
    simp only [eqToHom_trans]
  have hj : a.hom ≫ j' = j := by
    apply hsq.hom_ext
    · calc
        (a.hom ≫ j') ≫ cover
            = k.inv ≫ c.hom ≫ k'.hom ≫ j' ≫ cover := by
              rw [Category.assoc, ha_def]
              simp only [Category.assoc]
        _ = k.inv ≫ c.hom ≫ y'.fiber.obj.of.obj.map ≫
              pullback.fst Y.hom y'.base.hom := by rw [jy'.symm]
        _ = k.inv ≫ y.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y.base.hom := by rw [hmap]
        _ = k.inv ≫ k.hom ≫ j ≫ cover := by rw [jy]
        _ = j ≫ cover := by rw [← Category.assoc, k.inv_hom_id, Category.id_comp]
    · calc
        (a.hom ≫ j') ≫ (fst U X).left
            = a.hom ≫ (j' ≫ (fst U X).left) := by rw [Category.assoc]
        _ = a.hom ≫ (x'.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx' ≫ u) := by rw [ju']
        _ = (a.hom ≫ x'.fiber.obj.of.obj.curve.toBase) ≫ eqToHom hx' ≫ u := by
              rw [← Category.assoc]
        _ = (x.fiber.obj.of.obj.curve.toBase ≫ (eqToHom hbase).left) ≫
              eqToHom hx' ≫ u := by rw [hproj]
        _ = x.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx ≫ u := by
              rw [Category.assoc, Over.eqToHom_left hbase, eqToHom_trans_assoc]
        _ = j ≫ (fst U X).left := ju.symm
  have hmarks (t) : x.fiber.obj.of.obj.curve.marking t ≫ a.hom =
      (eqToHom hbase).left ≫ x'.fiber.obj.of.obj.curve.marking t := by
    apply (cancel_mono k'.inv).mp
    have ha_inv : a.hom ≫ k'.inv = k.inv ≫ c.hom := by
      rw [ha_def, Category.assoc, Category.assoc, k'.hom_inv_id, Category.comp_id]
    have hL : (x.fiber.obj.of.obj.curve.marking t ≫ a.hom) ≫ k'.inv =
        eqToHom (hx.trans hy.symm) ≫ y.fiber.obj.of.obj.curve.marking t ≫ c.hom := by
      rw [Category.assoc, ha_inv]
      rw [← Category.assoc, hx_k_inv t, Category.assoc]
    have hR : ((eqToHom hbase).left ≫ x'.fiber.obj.of.obj.curve.marking t) ≫ k'.inv =
        (eqToHom hbase).left ≫ eqToHom (hx'.trans hy'.symm) ≫
          y'.fiber.obj.of.obj.curve.marking t := by
      rw [Category.assoc, hx'_k'_inv t]
    rw [hL, hR, hmark t, hl_left, Over.eqToHom_left h, Over.eqToHom_left hbase]
    simp only [eqToHom_trans_assoc]
  have hmaps : a.hom ≫ x'.fiber.obj.of.obj.map ≫ pullback.fst X.hom x'.base.hom =
      x.fiber.obj.of.obj.map ≫ pullback.fst X.hom x.base.hom := by
    rw [← jx', ← Category.assoc, hj, jx]
  obtain ⟨i, hi, hi_map⟩ := markedMapTotalCurveMap_lift P hbase a hproj hmarks hmaps
  exact ⟨i, hi, by rw [hi_map]; exact ha⟩

end HodgeAtoms
