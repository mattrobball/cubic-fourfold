module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total.api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {S Y : Scheme.{0}} {s : Y ⟶ S} {n : ℕ}
    (P Q : (markedMapSlicePseudofunctor s n).ObjectProperty)
    [P.IsClosedUnderMapObj] [Q.IsClosedUnderMapObj]

/-- Forgetting an object property leaves the induced map of source curves unchanged. -/
theorem verticalCurveMap_forget {x y : P.fullsubcategory.CoGrothendieck} (f : x ⟶ y) :
    markedMapCurveMap ((map P.ι).map f) = markedMapTotalCurveMap P f := by
  rw [markedMapCurveMap_eq]
  unfold markedMapTotalCurveMap
  change (f.fiber.hom ≫ 𝟙 _).iso.hom.hom.curve.hom ≫ _ = _
  rw [Category.comp_id]
  rfl

/-- An identification after forgetting the two object properties induces a natural
identification of the marked curves preserving their maps into the common target. -/
theorem verticalCurveInclusion {C : Type 1} [Category.{0} C]
    (F : C ⥤ P.fullsubcategory.CoGrothendieck) (G : C ⥤ Q.fullsubcategory.CoGrothendieck)
    (e : F ⋙ map P.ι ≅ G ⋙ map Q.ι) :
    ∃ κ : ∀ x, (F.obj x).fiber.obj.of.obj.curve.total ≅ (G.obj x).fiber.obj.of.obj.curve.total,
      MarkedMapTotalCurveNatural P Q F G κ ∧ ∀ x,
      let ξ := (G.obj x).fiber.obj.of.obj
      let ζ := (F.obj x).fiber.obj.of.obj
      let d := (e.hom.app x).base.left
      (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d ∧
      (∀ i, ζ.curve.marking i ≫ (κ x).hom = d ≫ ξ.curve.marking i) ∧
      (κ x).hom ≫ ξ.map ≫ pullback.fst s (G.obj x).base.hom =
        ζ.map ≫ pullback.fst s (F.obj x).base.hom := by
  let κ (x : C) : (F.obj x).fiber.obj.of.obj.curve.total ≅ (G.obj x).fiber.obj.of.obj.curve.total :=
    ⟨markedMapCurveMap (e.hom.app x), markedMapCurveMap (e.inv.app x),
      by rw [← markedMapCurveMap_comp, Iso.hom_inv_id_app, markedMapCurveMap_id]; rfl,
      by rw [← markedMapCurveMap_comp, Iso.inv_hom_id_app, markedMapCurveMap_id]; rfl⟩
  refine ⟨κ, (markedMapTotalCurveNatural_iff P Q F G κ).mpr ?_, fun x => ?_⟩
  · intro x y f
    have h := congrArg (fun a => markedMapCurveMap a) (e.hom.naturality f)
    simp only [markedMapCurveMap_comp, Functor.comp_map, verticalCurveMap_forget] at h
    exact h
  · obtain ⟨h, u, v⟩ := markedMapCurveMap_cartesian (e.hom.app x)
    exact ⟨h.w, u, v⟩

end HodgeAtoms
